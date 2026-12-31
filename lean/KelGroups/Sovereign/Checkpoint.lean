/-
  KelGroups.Sovereign.Checkpoint — a group goes on from what it has come to,
  without the history before.

  A history only grows, and its head can be proved only with all of it. So a
  group that lives long can no longer be given to another server, and what
  somebody wrote stays for ever. A checkpoint is what a server needs of the past
  to judge what comes next, and nothing else:

  * of each group its head, the group its actions have made, and what the
    application keeps;
  * of each identity the group it is for, the digest of its last event and the
    keys it can change to. Of who left too: forgotten, they could come back with
    a key they had replaced (`CheckpointExample`).

  A server that has only the checkpoint accepts what one with the whole history
  accepts, refuses what it refuses, and comes to the same checkpoint
  (`same_as_with_the_history`).
-/
import KelGroups.Sovereign.Place

namespace KelGroups.Sovereign

open KERI.Crypto

/-- What a rotation is judged by is not the whole history of an identity but
    what it has come to: the keys promised for the next change. -/
structure Keys (C : Assumptions) where
  κ : Type
  start : κ
  next : κ → Event → κ
  rotOk : κ → Rotation → Bool
  same : ∀ kel r, C.rotOk kel r = rotOk (kel.foldl next start) r

/-- An application that judges its data by a state, made of the actions one
    after the other. -/
structure Judged (judge : Judge) where
  σ : Type
  start : σ
  next : σ → Action → σ
  ok : σ → Action → Bool
  same : ∀ chain a, judge chain a = ok (chain.foldl next start) a

variable {C : Assumptions} {judge : Judge} (K : Keys C) (J : Judged judge)

/-- What is kept of an identity. -/
structure Person where
  home : Option GroupId
  tip : Digest
  keys : K.κ

/-- What is kept of a group. -/
structure Point where
  head : Digest
  group : Group
  app : J.σ

/-- A server's state without any history. -/
structure Brief where
  person : Ident → Option (Person K)
  point : GroupId → Option (Point J)

/-! ## What is kept of a history -/

def person (kel : List Event) : Option (Person K) :=
  (tip C kel).map fun d => ⟨home kel, d, kel.foldl K.next K.start⟩

def point (skew : Nat) (chain : List Action) : Option (Point J) :=
  (head C chain).map fun d => ⟨d, group C skew chain, chain.foldl J.next J.start⟩

/-- The checkpoint of a state. -/
def State.brief (skew : Nat) (s : State) : Brief K J :=
  ⟨fun x => person K (s.kel x), fun g => point (C := C) J skew (s.chain g)⟩

/-! ## A server that has only that -/

variable {K J}

namespace Brief

/-- The group as it is: one that nobody has founded has nothing. -/
def group (b : Brief K J) (gid : GroupId) : Group := ((b.point gid).map (·.group)).getD Group.none

def app (b : Brief K J) (gid : GroupId) : J.σ := ((b.point gid).map (·.app)).getD J.start

def madeFor (b : Brief K J) (gid : GroupId) (x : Ident) : Bool :=
  (b.person x).bind (·.home) == some gid

def host (b : Brief K J) (e : Inception) : Option (Brief K J) :=
  if (b.person e.pfx).isNone && C.icpOk e then
    some ⟨upd b.person e.pfx (some ⟨some e.home, C.digest (.icp e), K.next K.start (.icp e)⟩), b.point⟩
  else none

def rotate (b : Brief K J) (r : Rotation) : Option (Brief K J) :=
  match b.person r.pfx with
  | some p =>
    if K.rotOk p.keys r && p.tip == r.p then
      some ⟨upd b.person r.pfx (some ⟨p.home, C.digest (.rot r), K.next p.keys (.rot r)⟩), b.point⟩
    else none
  | none => none

/-- The same conditions as `Admissible`, asked of the checkpoint. -/
def Admissible (skew : Nat) (now : Nat) (b : Brief K J) (a : Action) : Prop :=
  C.sigOk a = true ∧
  (b.person a.signer).map (·.tip) = some a.p ∧
  (b.point a.gid).map (·.head) = a.prev ∧
  (a.payload.isGenesis = true →
    (b.point a.gid).isNone = true ∧ a.gid = a.signer ∧
      (b.person a.signer).bind (·.home) = some a.gid) ∧
  groupOk skew (b.madeFor a.gid) (fun _ x => J.ok (b.app a.gid) x) now [] (b.group a.gid) a = true

instance (skew now : Nat) (b : Brief K J) (a : Action) : Decidable (Admissible skew now b a) := by
  unfold Admissible; infer_instance

def append (skew : Nat) (b : Brief K J) (a : Action) : Brief K J :=
  { person := upd b.person a.signer ((b.person a.signer).map fun p =>
      ⟨p.home, C.digest (.ixn a), K.next p.keys (.ixn a)⟩)
    point := upd b.point a.gid
      (some ⟨C.digest (.ixn a), ((b.group a.gid).step (idOf C) skew a).group,
        J.next (b.app a.gid) a⟩) }

def admit (skew : Nat) (now : Nat) (b : Brief K J) (a : Action) : Option (Brief K J) :=
  if Admissible skew now b a then some (b.append skew a) else none

/-- One operation: none when it is refused. -/
def perform (skew : Nat) (b : Brief K J) : Op → Option (Brief K J)
  | .host e => b.host e
  | .rotate r => b.rotate r
  | .admit now a => b.admit skew now a

/-- Any number of operations: what is refused changes nothing. -/
def run (skew : Nat) (b : Brief K J) (ops : List Op) : Brief K J :=
  ops.foldl (fun b op => (b.perform skew op).getD b) b

end Brief

/-! ## It does the same -/

variable (K J)

theorem person_none {kel : List Event} : (person K kel).isNone = kel.isEmpty := by
  cases kel <;> simp [person, tip, List.getLast?_cons]

theorem point_none {skew : Nat} {chain : List Action} :
    (point (C := C) J skew chain).isNone = chain.isEmpty := by
  cases chain <;> simp [point, head, List.getLast?_cons]

theorem person_home (kel : List Event) : (person K kel).bind (·.home) = home kel := by
  cases kel <;> simp [person, tip, home, List.getLast?_cons]

theorem person_tip (kel : List Event) : (person K kel).map (·.tip) = tip C kel := by
  simp [person, Function.comp_def]

theorem point_head (skew : Nat) (chain : List Action) :
    (point (C := C) J skew chain).map (·.head) = head C chain := by
  simp [point, Function.comp_def]

theorem home_snoc {kel : List Event} (e : Event) (h : kel ≠ []) :
    home (kel ++ [e]) = home kel := by
  cases kel with
  | nil => exact absurd rfl h
  | cons x xs => cases x <;> rfl

theorem person_snoc {kel : List Event} (e : Event) (h : kel ≠ []) :
    person K (kel ++ [e]) =
      (person K kel).map fun p => (⟨p.home, C.digest e, K.next p.keys e⟩ : Person K) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr h)
  simp [person, tip, hx, home_snoc e h]

theorem brief_group (skew : Nat) (s : State) (gid : GroupId) :
    (s.brief K J skew).group gid = group C skew (s.chain gid) := by
  simp only [Brief.group, State.brief]
  cases h : s.chain gid with
  | nil => simp [point, head, group, replay]
  | cons x xs => simp [point, head, List.getLast?_cons]

theorem brief_app (skew : Nat) (s : State) (gid : GroupId) :
    (s.brief K J skew).app gid = (s.chain gid).foldl J.next J.start := by
  simp only [Brief.app, State.brief]
  cases h : s.chain gid with
  | nil => simp [point, head]
  | cons x xs => simp [point, head, List.getLast?_cons]

theorem brief_madeFor (skew : Nat) (s : State) (gid : GroupId) :
    (s.brief K J skew).madeFor gid = madeFor s gid := by
  funext x
  simp only [Brief.madeFor, State.brief, person_home, madeFor]

theorem map_upd {α β : Type} (f : α → β) (g : Nat → α) (i : Nat) (v : α) :
    (fun j => f (upd g i v j)) = upd (fun j => f (g j)) i (f v) := by
  funext j; simp only [upd]; split <;> rfl

/-- The checkpoint admits an action exactly when the history does. -/
theorem brief_admissible (skew now : Nat) (s : State) (a : Action) :
    Brief.Admissible skew now (s.brief K J skew) a ↔ Admissible C skew judge now s a := by
  have hg : groupOk skew ((s.brief K J skew).madeFor a.gid)
      (fun _ x => J.ok ((s.brief K J skew).app a.gid) x) now []
        ((s.brief K J skew).group a.gid) a =
      groupOk skew (madeFor s a.gid) judge now (s.chain a.gid) (group C skew (s.chain a.gid)) a := by
    rw [brief_madeFor, brief_group]
    simp only [groupOk, appOk]
    cases a.payload <;> simp only [brief_app, ← J.same]
  unfold Brief.Admissible Admissible
  rw [hg]
  simp only [State.brief, person_tip, point_head, person_home, point_none, List.isEmpty_iff]

/-- Whatever is asked, a server that has only the checkpoint gives the answer of
    one that has the history, and what it has then is the checkpoint of what that
    one has. -/
theorem same_as_with_the_history (skew : Nat) (s : State) (op : Op) :
    (s.brief K J skew).perform skew op =
      (perform C skew judge s op).map (State.brief K J skew) := by
  cases op with
  | host e =>
    simp only [Brief.perform, perform, Brief.host, host]
    have : ((s.brief K J skew).person e.pfx).isNone = (s.kel e.pfx).isEmpty := person_none K
    rw [this]
    split
    · simp only [Option.map_some, Option.some.injEq, State.brief, map_upd]
      congr 1
    · rfl
  | rotate r =>
    simp only [Brief.perform, perform, Brief.rotate, rotate]
    cases hk : s.kel r.pfx with
    | nil => simp [State.brief, hk, person, tip]
    | cons x xs =>
      have hne : s.kel r.pfx ≠ [] := by simp [hk]
      obtain ⟨p, hp⟩ : ∃ p, person K (s.kel r.pfx) = some p := by
        rw [← Option.isSome_iff_exists, ← Option.not_isNone, person_none]; simp [hk]
      have ht : tip C (s.kel r.pfx) = some p.tip := by rw [← person_tip K, hp]; rfl
      have hks : p.keys = (s.kel r.pfx).foldl K.next K.start := by
        simp only [person, Option.map_eq_some_iff] at hp
        obtain ⟨_, _, rfl⟩ := hp; rfl
      rw [← hk]
      simp only [State.brief, hp, ht, K.same, ← hks]
      by_cases hc : K.rotOk p.keys r = true ∧ p.tip = r.p
      · simp only [hc.1, hc.2, beq_self_eq_true, Bool.and_self, if_true, Option.map_some,
          Option.some.injEq]
        simp only [State.brief, map_upd, person_snoc K _ hne, hp, Option.map_some]
      · have h1 : ¬ ((K.rotOk p.keys r && p.tip == r.p) = true) := by simpa using hc
        have h2 : ¬ ((K.rotOk p.keys r && some p.tip == some r.p) = true) := by simpa using hc
        rw [if_neg h1, if_neg h2]; rfl
  | admit now a =>
    simp only [Brief.perform, perform, Brief.admit, admit]
    by_cases h : Admissible C skew judge now s a
    · rw [if_pos ((brief_admissible K J skew now s a).mpr h), if_pos h]
      have hne : s.kel a.signer ≠ [] := by
        intro e; have := h.2.1; simp [e, tip] at this
      simp only [Option.map_some, Option.some.injEq, Brief.append, State.append,
        brief_group, brief_app]
      simp only [State.brief, map_upd, person_snoc K _ hne]
      congr 1
      congr 1
      simp [point, head, group, replay, List.foldl_append]
    · rw [if_neg (fun h' => h ((brief_admissible K J skew now s a).mp h')), if_neg h]; rfl

theorem map_getD {α β : Type} (f : α → β) (o : Option α) (a : α) :
    (o.map f).getD (f a) = f (o.getD a) := by cases o <;> rfl

/-- And so for all that is ever asked: nothing of the history before a
    checkpoint is needed after it. -/
theorem goes_on_the_same (skew : Nat) (ops : List Op) : ∀ s : State,
    (s.brief K J skew).run skew ops =
      (ops.foldl (step C skew judge) s).brief K J skew := by
  induction ops with
  | nil => intro s; rfl
  | cons op ops ih =>
    intro s
    have hs : ((s.brief K J skew).perform skew op).getD (s.brief K J skew) =
        (step C skew judge s op).brief K J skew := by
      rw [same_as_with_the_history, map_getD]
      cases op <;> rfl
    simp only [Brief.run, List.foldl_cons, hs]
    exact ih _

/-! ## One group alone -/

variable {K J} in
/-- What a checkpoint has of one group: it, and the identities made for it. -/
def Brief.only (b : Brief K J) (gid : GroupId) : Brief K J :=
  ⟨fun x => if b.madeFor gid x then b.person x else none,
    fun g => if g = gid then b.point g else none⟩

/-- Every hosted history starts with the inception its identifier comes from. -/
def StartsWell (s : State) : Prop :=
  ∀ i, s.kel i ≠ [] → ∃ e rest, s.kel i = .icp e :: rest ∧ C.icpOk e = true ∧ e.pfx = i

theorem starts_well_step {skew : Nat} {s : State} (h : StartsWell (C := C) s) (op : Op) :
    StartsWell (C := C) (step C skew judge s op) := by
  have grow : ∀ (x : Ident) (ev : Event), s.kel x ≠ [] → ∀ i,
      upd s.kel x (s.kel x ++ [ev]) i ≠ [] →
      ∃ e rest, upd s.kel x (s.kel x ++ [ev]) i = .icp e :: rest ∧ C.icpOk e = true ∧ e.pfx = i := by
    intro x ev hx i hi
    by_cases hix : i = x
    · subst hix
      obtain ⟨e, rest, hk, h1, h2⟩ := h i hx
      exact ⟨e, rest ++ [ev], by simp [upd, hk], h1, h2⟩
    · simp only [upd, if_neg hix] at hi ⊢; exact h i hi
  have tipped : ∀ {x : Ident} {d : Digest}, tip C (s.kel x) = some d → s.kel x ≠ [] := by
    intro x d ht e; simp [e, tip] at ht
  cases op with
  | host e =>
    simp only [step, host]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      intro i hi
      by_cases hix : i = e.pfx
      · subst hix; exact ⟨e, [], by simp [upd], hc.2, rfl⟩
      · simp only [Option.getD_some, upd, if_neg hix] at hi ⊢; exact h i hi
    · exact h
  | rotate r =>
    simp only [step, rotate]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact grow r.pfx _ (tipped hc.2)
    · exact h
  | admit now a =>
    simp only [step, admit]
    split
    · rename_i hc
      exact grow a.signer _ (tipped hc.2.1)
    · exact h

theorem starts_well {skew : Nat} {s : State} (h : Reachable C skew judge s) :
    StartsWell (C := C) s := by
  induction h with
  | refl => intro i hi; exact absurd rfl hi
  | tail op _ ih => exact starts_well_step ih op

variable {K J} in
theorem only_madeFor (b : Brief K J) (gid : GroupId) :
    (b.only gid).madeFor gid = b.madeFor gid := by
  funext x
  simp only [Brief.madeFor, Brief.only]
  split
  · rfl
  · rename_i h; simpa [Brief.madeFor] using h

/-- Whatever is asked about a group, a server that was given that group alone
    answers as the one that has every other group too, and all the history. -/
theorem only_the_same {skew : Nat} {s : State} (hr : Reachable C skew judge s)
    {gid : GroupId} {op : Op} (hc : op.concerns s gid = true) :
    ((s.brief K J skew).only gid).perform skew op =
      ((s.brief K J skew).perform skew op).map (·.only gid) := by
  have made : ∀ x, (s.brief K J skew).madeFor gid x = (home (s.kel x) == some gid) := by
    intro x; rw [brief_madeFor]; rfl
  cases op with
  | host e =>
    simp only [Op.concerns, beq_iff_eq] at hc
    simp only [Brief.perform, Brief.host, Brief.only]
    by_cases hk : s.kel e.pfx = []
    · have hp : (s.brief K J skew).person e.pfx = none := by
        simp [State.brief, person, tip, hk]
      by_cases hok : C.icpOk e = true
      · simp only [hp, hok, ite_self, Option.isNone_none, Bool.and_self, if_true,
          Option.map_some, Option.some.injEq, Brief.mk.injEq, and_true]
        funext x
        by_cases hx : x = e.pfx
        · subst hx; simp [upd, Brief.madeFor, hc]
        · simp [upd, hx, Brief.madeFor]
      · simp [hp, hok]
    · obtain ⟨e', rest, hk', hok', hpfx⟩ := starts_well hr _ hk
      have hsome : ((s.brief K J skew).person e.pfx).isNone = false := by
        simp [State.brief, person_none, hk]
      by_cases hok : C.icpOk e = true
      · have := C.icp_unique e' e hok' hok hpfx
        subst this
        have hm : (s.brief K J skew).madeFor gid e'.pfx = true := by
          rw [made, hk']; simp [home, hc]
        simp [hm, hsome]
      · simp [hok]
  | rotate r =>
    simp only [Op.concerns] at hc
    have hm : (s.brief K J skew).madeFor gid r.pfx = true := by rw [made]; exact hc
    simp only [Brief.perform, Brief.rotate, Brief.only, hm, if_true]
    cases hp : (s.brief K J skew).person r.pfx with
    | none => rfl
    | some p =>
      have hh : p.home = some gid := by simpa [Brief.madeFor, hp] using hm
      simp only
      split
      · simp only [Option.map_some, Option.some.injEq, Brief.mk.injEq, and_true]
        funext x
        by_cases hx : x = r.pfx
        · subst hx; simp [upd, Brief.madeFor, hh]
        · simp [upd, hx, Brief.madeFor]
      · rfl
  | admit now a =>
    simp only [Op.concerns, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, _⟩ := hc
    by_cases hm : (s.brief K J skew).madeFor a.gid a.signer = true
    · have hh : ∃ p, (s.brief K J skew).person a.signer = some p ∧ p.home = some a.gid := by
        simpa [Brief.madeFor, Option.bind_eq_some_iff] using hm
      obtain ⟨p, hp, hh⟩ := hh
      have hadm : Brief.Admissible skew now ((s.brief K J skew).only a.gid) a ↔
          Brief.Admissible skew now (s.brief K J skew) a := by
        unfold Brief.Admissible
        rw [only_madeFor]
        simp only [Brief.only, Brief.group, Brief.app, hm, if_true]
      simp only [Brief.perform, Brief.admit]
      by_cases h : Brief.Admissible skew now (s.brief K J skew) a
      · rw [if_pos h, if_pos (hadm.mpr h)]
        simp only [Option.map_some, Option.some.injEq, Brief.append, Brief.only, Brief.mk.injEq]
        constructor
        · funext x
          by_cases hx : x = a.signer
          · subst hx; simp [upd, Brief.madeFor, hp, hh]
          · simp [upd, hx, Brief.madeFor]
        · funext g
          by_cases hg : g = a.gid
          · subst hg; simp [upd, Brief.group, Brief.app]
          · simp [upd, hg]
      · rw [if_neg h, if_neg (fun h' => h (hadm.mp h'))]; rfl
    · -- the signer is of no such group: neither server takes it
      have h1 : ¬ Brief.Admissible skew now ((s.brief K J skew).only a.gid) a := by
        intro h; have := h.2.1; simp [Brief.only, hm] at this
      have h2 : ¬ Brief.Admissible skew now (s.brief K J skew) a := by
        intro h
        have := signer_home C (inv_reachable C hr) ((brief_admissible K J skew now s a).mp h)
        apply hm; rw [made]; simpa using this
      simp only [Brief.perform, Brief.admit]
      rw [if_neg h1, if_neg h2]; rfl

/-! ## Who has signed for it

  A checkpoint says what a group has come to at one action of its history, and
  whoever has not that history has to take somebody's word. The admins give it:
  each makes the checkpoint again from the history, and signs the action it
  stands at and its print. It is enough when more have signed than have not, as
  for the keys a newcomer is handed. -/

/-- An admin's word for a checkpoint, and the admins there are after it. -/
structure Vouch where
  signer : Ident
  at_ : Digest
  print : Nat
  admins : List Ident

/-- The admins who have signed for this print at this action, each once; the
    newest word first. -/
def vouched (at_ : Digest) (print : Nat) : List Vouch → List Ident
  | [] => []
  | w :: past =>
    let before := vouched at_ print past
    if w.at_ == at_ && w.print == print && w.admins.contains w.signer &&
        !before.contains w.signer
    then w.signer :: before else before

/-- The admins who have not. -/
def unvouched (who admins : List Ident) : List Ident := admins.filter (!who.contains ·)

/-- More have signed than have not. -/
def vouchedEnough (at_ : Digest) (print : Nat) : List Vouch → Bool
  | [] => false
  | w :: past =>
    let who := vouched at_ print (w :: past)
    decide ((unvouched who w.admins).length < who.length)

theorem vouched_nodup (at_ : Digest) (print : Nat) :
    ∀ ws : List Vouch, (vouched at_ print ws).Nodup := by
  intro ws
  induction ws with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
    simp only [vouched]
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact List.nodup_cons.mpr ⟨fun hm => by simp [hm] at h, ih⟩
    · exact ih

/-- Who counts did sign this, as an admin. -/
theorem vouched_wrote {at_ : Digest} {print : Nat} {x : Ident} :
    ∀ {ws : List Vouch}, x ∈ vouched at_ print ws →
      ∃ w ∈ ws, w.signer = x ∧ w.at_ = at_ ∧ w.print = print ∧ x ∈ w.admins := by
  intro ws
  induction ws with
  | nil => intro h; cases h
  | cons w ws ih =>
    intro h
    simp only [vouched] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨w, List.mem_cons_self .., rfl, hc.1.1.1, hc.1.1.2, hc.1.2⟩
      · obtain ⟨v, hv, r⟩ := ih h; exact ⟨v, List.mem_cons_of_mem _ hv, r⟩
    · obtain ⟨v, hv, r⟩ := ih h; exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

/-- One of those who signed is honest: then what was handed over is what the
    group had come to there. `print` tells the two apart. -/
theorem one_honest_admin {β : Type} {print : β → Nat} {handed true_ : β} {at_ : Digest}
    {ws : List Vouch} {x : Ident} (apart : print handed = print true_ → handed = true_)
    (hx : x ∈ vouched at_ (print handed) ws)
    (honest : ∀ w ∈ ws, w.signer = x → w.at_ = at_ → w.print = print true_) :
    handed = true_ := by
  obtain ⟨w, hw, hs, ha, hp, _⟩ := vouched_wrote hx
  exact apart (hp.symm.trans (honest w hw hs ha))

/-- More than half have signed, and at most half of those who can be asked would
    sign for what is false: then it is what the group had come to. -/
theorem majority_vouched_is_right {β : Type} {print : β → Nat} {handed true_ : β}
    {at_ : Digest} {w : Vouch} {past : List Vouch} {false_ : Ident → Bool}
    (apart : print handed = print true_ → handed = true_)
    (h : vouchedEnough at_ (print handed) (w :: past) = true)
    (half : let who := vouched at_ (print handed) (w :: past)
      2 * ((who ++ unvouched who w.admins).filter false_).length
        ≤ (who ++ unvouched who w.admins).length)
    (honest : ∀ v ∈ w :: past, false_ v.signer = false → v.at_ = at_ → v.print = print true_) :
    handed = true_ := by
  have he := of_decide_eq_true h
  obtain ⟨x, hx, hf⟩ : ∃ x ∈ vouched at_ (print handed) (w :: past), false_ x = false := by
    apply Classical.byContradiction
    intro no
    have all : (vouched at_ (print handed) (w :: past)).filter false_
        = vouched at_ (print handed) (w :: past) :=
      List.filter_eq_self.mpr fun x hx => by
        cases hf : false_ x with
        | true => rfl
        | false => exact absurd ⟨x, hx, hf⟩ no
    simp only [List.filter_append, all, List.length_append] at half
    omega
  exact one_honest_admin apart hx fun v hv hs ha => honest v hv (hs ▸ hf) ha

/-- A group given to another server by its checkpoint and what was asked since:
    where one admin who signed is honest, that server has of the group what one
    with all the history has. -/
theorem given_on {skew : Nat} {s : State} (hr : Reachable C skew judge s) {gid : GroupId}
    {print : Brief K J → Nat} {handed : Brief K J} {at_ : Digest} {ws : List Vouch} {x : Ident}
    (apart : print handed = print ((s.brief K J skew).only gid) →
      handed = (s.brief K J skew).only gid)
    (hx : x ∈ vouched at_ (print handed) ws)
    (honest : ∀ w ∈ ws, w.signer = x → w.at_ = at_ →
      w.print = print ((s.brief K J skew).only gid)) :
    ∀ ops : List Op, (∀ l op r, ops = l ++ op :: r →
        op.concerns (l.foldl (step C skew judge) s) gid = true) →
      handed.run skew ops =
        ((ops.foldl (step C skew judge) s).brief K J skew).only gid := by
  rw [one_honest_admin apart hx honest]
  clear honest hx apart handed
  intro ops
  induction ops generalizing s with
  | nil => intro _; rfl
  | cons op ops ih =>
    intro hc
    have h1 := only_the_same K J hr (hc [] op ops rfl)
    have hs : (((s.brief K J skew).only gid).perform skew op).getD ((s.brief K J skew).only gid) =
        ((step C skew judge s op).brief K J skew).only gid := by
      rw [h1, map_getD (Brief.only · gid), same_as_with_the_history, map_getD]
      cases op <;> rfl
    simp only [Brief.run, List.foldl_cons, hs]
    exact ih (hr.tail op) fun l o r e => hc (op :: l) o r (by rw [e]; rfl)

end KelGroups.Sovereign
