/-
  KelGroups.Sovereign.OwnRules — the group's own rules by version.

  An application's rules have a version in the settings of the group, and only
  the members' programs need them. The group's own rules — who is a member, what
  the admins decide, the waits, which keys and signatures are good — are applied
  by the server too. They have had one version so far. This file says what more
  than one would be; nothing here is in the programs yet. Which setting holds the
  version is left open: `version` reads it.

  * The founding action is met by the version it names, so a group can start with
    the newest rules. Any other action is met by the version the group had as its
    last action left it, and that version also says what the time in between
    brings: time is itself among these rules, so newer ones cannot say when they
    begin. An adoption that comes into force with the waiting time is seen by the
    next action, which the older rules still meet, and the newer ones meet the one
    after. The application's version is read on the group as the own rules in force
    make it for the action (`appVersion`).
  * A new identity and a change of key are judged by the version of the group they
    are for. Before the group is founded no version is in force: any that the
    server has may take them, and the founding action is taken only if the whole
    history of its signer is right by the version it names.
  * What a group is at a later time is said by the version it has: a program
    without it shows nothing (`shown`).

  A version that takes another kind of signature has to go on taking a change to
  the key promised before, signed by that key whatever its kind. Then every
  member goes on, with two changes of key (`everybody_goes_on`). One that does not
  leaves the member where they are for ever (`stuck`), on every server, and the
  version never goes back.

  That it never goes back is a condition on every version (`never_back`): today's
  rules take settings with any number in them, so whatever setting comes to hold the
  version, the rules that first read it also have to refuse a lower one.
-/
import KelGroups.Sovereign.Kinds

namespace KelGroups.Sovereign.OwnRules

open KERI.Crypto

/-- One version of the group's own rules. -/
structure Own where
  /-- Whether an inception or a change of key is right after a history. -/
  keyOk : List Event → Event → Bool
  /-- Whether a server takes an action, by its clock. -/
  takes : State → Nat → Action → Bool
  /-- The group as time alone leaves it. -/
  passes : Group → Nat → Group
  /-- The group an action is judged on. -/
  judgedOn : Group → Action → Group
  /-- What an action does, with what the application is told of it. -/
  step : Group → Action → Stepped

/-- The versions a server or a program has. -/
structure Has where
  rules : Nat → Option Own
  known : List Nat

/-- Some version one has says so. -/
def Has.some (has : Has) (p : Own → Bool) : Bool :=
  has.known.any fun v => (has.rules v).any p

/-- Why something is not taken: the version in force is not among those one has, or
    it is not right. A person is told to get a newer program in the first case, and
    in the second that what they were given is false. -/
inductive Stop where
  | newer
  | notRight
  deriving DecidableEq, Repr

section
variable (version : Config → Nat)

/-- The version an action is met by. -/
def metBy (g : Group) (a : Action) : Nat :=
  match a.payload with
  | .genesis c _ => version c
  | _ => version g.config

/-- The group after a chain, oldest action first; none as soon as a version in
    force is missing. -/
def follow (has : Has) (g : Group) : List Action → Option Group
  | [] => some g
  | a :: rest => (has.rules (metBy version g a)).bind fun own =>
      follow has (own.step g a).group rest

def groupBy (has : Has) (chain : List Action) : Option Group :=
  follow version has Group.none chain

/-- What a program shows of a group at the time `t`. -/
def shown (has : Has) (chain : List Action) (t : Nat) : Option Group :=
  (groupBy version has chain).bind fun g =>
    (has.rules (version g.config)).map fun own => own.passes g t

/-- The version of the application's rules an action is met by. -/
def appVersion (has : Has) (g : Group) (a : Action) : Option Nat :=
  match a.payload with
  | .genesis c _ => some c.rules
  | _ => (has.rules (version g.config)).map fun own => (own.judgedOn g a).config.rules

/-- The changes of key and the inception of a history are right, each where it
    stands. -/
def Own.right (own : Own) (before : List Event) : List Event → Bool
  | [] => true
  | e :: rest =>
    (match e with
      | .ixn _ => true
      | _ => own.keyOk before e) && own.right (before ++ [e]) rest

/-- The server with one more event in someone's history. -/
def State.with (s : State) (x : Ident) (e : Event) : State :=
  { s with kel := upd s.kel x (s.kel x ++ [e]) }

/-- An inception or a change of key of `x`, whose identity is for the group `gid`. -/
def keyEvent (has : Has) (s : State) (gid : Option GroupId) (x : Ident) (e : Event) :
    Except Stop State :=
  let chain := (gid.map s.chain).getD []
  if chain.isEmpty then
    if has.some fun own => own.keyOk (s.kel x) e then .ok (State.with s x e)
    else .error .notRight
  else
    match (groupBy version has chain).bind fun g => has.rules (version g.config) with
    | none => .error .newer
    | some own => if own.keyOk (s.kel x) e then .ok (State.with s x e) else .error .notRight

/-- One operation of a server that has these versions. -/
def serve (has : Has) (s : State) : Op → Except Stop State
  | .host e => keyEvent version has s (some e.home) e.pfx (.icp e)
  | .rotate r => keyEvent version has s (home (s.kel r.pfx)) r.pfx (.rot r)
  | .admit now a =>
    match (groupBy version has (s.chain a.gid)).bind fun g =>
        has.rules (metBy version g a) with
    | none => .error .newer
    | some own =>
      if own.takes s now a && (!a.payload.isGenesis || own.right [] (s.kel a.signer))
      then .ok (s.append a) else .error .notRight

end

/-- The newer has every version of the older, unchanged. -/
structure Extends (newer older : Has) : Prop where
  rules : ∀ v own, older.rules v = some own → newer.rules v = some own
  known : ∀ v ∈ older.known, v ∈ newer.known

/-- Two have the same rules for every version that both have. -/
def Agree (a b : Has) : Prop :=
  ∀ v own own', a.rules v = some own → b.rules v = some own' → own = own'

variable {version : Config → Nat}

/-! ## The past does not move -/

theorem follow_extends {newer older : Has} (h : Extends newer older) :
    ∀ (chain : List Action) (g : Group) {last : Group},
      follow version older g chain = some last → follow version newer g chain = some last
  | [], _, _, hf => hf
  | a :: rest, g, last, hf => by
    obtain ⟨own, ho, hr⟩ := Option.bind_eq_some_iff.mp hf
    simp only [follow, h.rules _ _ ho, Option.bind_some]
    exact follow_extends h rest _ hr

/-- **The past does not move**: the group an older program makes of a chain is the
    one a newer program makes of it. -/
theorem past_does_not_move {newer older : Has} (h : Extends newer older)
    {chain : List Action} {g : Group} (hg : groupBy version older chain = some g) :
    groupBy version newer chain = some g :=
  follow_extends h chain _ hg

theorem follow_agree {a b : Has} (h : Agree a b) :
    ∀ (chain : List Action) (g : Group) {x y : Group},
      follow version a g chain = some x → follow version b g chain = some y → x = y
  | [], _, x, y, hx, hy => by cases hx; cases hy; rfl
  | act :: rest, g, x, y, hx, hy => by
    obtain ⟨own, ho, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨own', ho', hy⟩ := Option.bind_eq_some_iff.mp hy
    cases h _ _ _ ho ho'
    exact follow_agree h rest _ hx hy

/-- **Two programs that show a group at a time show the same**, also when only time
    has passed since its last action. -/
theorem shown_the_same {a b : Has} (h : Agree a b) {chain : List Action} {t : Nat}
    {x y : Group} (hx : shown version a chain t = some x)
    (hy : shown version b chain t = some y) : x = y := by
  obtain ⟨g, hg, hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨g', hg', hy⟩ := Option.bind_eq_some_iff.mp hy
  cases follow_agree h chain _ hg hg'
  obtain ⟨own, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨own', ho', rfl⟩ := Option.map_eq_some_iff.mp hy
  cases h _ _ _ ho ho'
  rfl

/-- **Who has not the version in force shows nothing**, from the action that brings
    it on. -/
theorem without_the_version_nothing_is_shown {has : Has} {chain : List Action} {g : Group}
    (hg : groupBy version has chain = some g) (h : has.rules (version g.config) = none)
    (t : Nat) : shown version has chain t = none := by
  simp [shown, hg, h]

/-- **Nor does it take anything**, and says that it is behind, not that the action is
    false. -/
theorem without_the_version_nothing_is_taken {has : Has} {s : State} {g : Group} {a : Action}
    (hg : groupBy version has (s.chain a.gid) = some g)
    (h : has.rules (version g.config) = none) (later : a.payload.isGenesis = false)
    (now : Nat) : serve version has s (.admit now a) = .error .newer := by
  have met : metBy version g a = version g.config := by
    unfold metBy; split
    · next c k hp => simp [hp, Payload.isGenesis] at later
    · rfl
  simp [serve, hg, met, h]

theorem some_extends {newer older : Has} (h : Extends newer older) {p : Own → Bool}
    (hp : older.some p = true) : newer.some p = true := by
  obtain ⟨v, hv, hp⟩ := List.any_eq_true.mp hp
  refine List.any_eq_true.mpr ⟨v, h.known v hv, ?_⟩
  cases ho : older.rules v with
  | none => simp [ho] at hp
  | some own => rw [h.rules _ _ ho]; simpa [ho] using hp

/-- **What the older server takes the newer takes too**, with the same result. -/
theorem taken_by_the_newer {newer older : Has} (h : Extends newer older) {s s' : State}
    {op : Op} (taken : serve version older s op = .ok s') :
    serve version newer s op = .ok s' := by
  have key : ∀ (gid : Option GroupId) (x : Ident) (e : Event),
      keyEvent version older s gid x e = .ok s' → keyEvent version newer s gid x e = .ok s' := by
    intro gid x e ht
    unfold keyEvent at ht ⊢
    simp only at ht ⊢
    split at ht
    · next absent =>
      rw [if_pos absent]
      split at ht
      · next ok => rw [if_pos (some_extends h ok)]; exact ht
      · cases ht
    · next founded =>
      rw [if_neg founded]
      split at ht
      · cases ht
      · next own ho =>
        obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
        simp only [past_does_not_move h hg, Option.bind_some, h.rules _ _ ho]
        exact ht
  cases op with
  | host e => exact key _ _ _ taken
  | rotate r => exact key _ _ _ taken
  | admit now a =>
    unfold serve at taken ⊢
    simp only at taken ⊢
    split at taken
    · cases taken
    · next own ho =>
      obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
      simp only [past_does_not_move h hg, Option.bind_some, h.rules _ _ ho]
      exact taken

/-- **Two servers never give two answers to an action**: they do the same, or one
    says that it is behind. -/
theorem one_answer {a b : Has} (h : Agree a b) (s : State) (now : Nat) (act : Action) :
    serve version a s (.admit now act) = .error .newer ∨
      serve version b s (.admit now act) = .error .newer ∨
      serve version a s (.admit now act) = serve version b s (.admit now act) := by
  cases ho : (groupBy version a (s.chain act.gid)).bind fun g =>
      a.rules (metBy version g act) with
  | none => exact .inl (by simp only [serve, ho])
  | some own =>
    cases ho' : (groupBy version b (s.chain act.gid)).bind fun g =>
        b.rules (metBy version g act) with
    | none => exact .inr (.inl (by simp only [serve, ho']))
    | some own' =>
      refine .inr (.inr ?_)
      simp only [serve, ho, ho']
      obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨g', hg', ho'⟩ := Option.bind_eq_some_iff.mp ho'
      cases follow_agree h _ _ hg hg'
      cases h _ _ _ ho ho'
      rfl

/-- What holds of a group through every version, when each version keeps it. -/
theorem kept_through_every_version {has : Has} {P : Group → Prop}
    (keeps : ∀ v own, has.rules v = some own → ∀ g a, P g → P (own.step g a).group) :
    ∀ (chain : List Action) (g : Group) {last : Group},
      follow version has g chain = some last → P g → P last
  | [], _, _, hf, p => by cases hf; exact p
  | a :: rest, g, last, hf, p => by
    obtain ⟨own, ho, hr⟩ := Option.bind_eq_some_iff.mp hf
    exact kept_through_every_version keeps rest _ hr (keeps _ own ho g a p)

/-- **The version never goes back** once a group is founded, when no version's step
    brings an older one. -/
theorem never_back {has : Has}
    (onward : ∀ v own, has.rules v = some own → ∀ g a, a.payload.isGenesis = false →
      version g.config ≤ version (own.step g a).group.config) :
    ∀ (rest : List Action) (g : Group) {last : Group},
      (∀ a ∈ rest, a.payload.isGenesis = false) →
      follow version has g rest = some last → version g.config ≤ version last.config
  | [], _, _, _, hf => by cases hf; exact Nat.le_refl _
  | a :: rest, g, last, once, hf => by
    obtain ⟨own, ho, hr⟩ := Option.bind_eq_some_iff.mp hf
    exact Nat.le_trans (onward _ own ho g a (once a List.mem_cons_self))
      (never_back onward rest _ (fun b hb => once b (List.mem_cons_of_mem _ hb)) hr)

/-! ## The rules of today are the first version -/

section
variable (C : Assumptions) (skew : Nat) (judge : Judge)

/-- Today's rules, as one version. -/
def first : Own where
  keyOk kel
    | .icp e => kel.isEmpty && C.icpOk e
    | .rot r => C.rotOk kel r && tip C kel == some r.p
    | .ixn _ => false
  takes s now a := decide (Admissible C skew judge now s a)
  passes g t := (advance g t).1
  judgedOn := Group.judgedOn
  step g a := g.step (idOf C) skew a

variable {C skew judge}

theorem follow_today {has : Has} (all : ∀ c, has.rules (version c) = some (first C skew judge)) :
    ∀ (chain : List Action) (g : Group),
      follow version has g chain
        = some (chain.foldl (fun g a => (g.step (idOf C) skew a).group) g)
  | [], _ => rfl
  | a :: rest, g => by
    have met : has.rules (metBy version g a) = some (first C skew judge) := by
      unfold metBy; split <;> exact all _
    simp only [follow, met, Option.bind_some, List.foldl_cons]
    exact follow_today all rest _

/-- With today's rules alone the group of a chain is the one it always was. -/
theorem group_today {has : Has} (all : ∀ c, has.rules (version c) = some (first C skew judge))
    (chain : List Action) : groupBy version has chain = some (group C skew chain) :=
  follow_today all chain _

theorem right_snoc (own : Own) (before kel : List Event) (e : Event) :
    own.right before (kel ++ [e]) = (own.right before kel &&
      match e with
      | .ixn _ => true
      | _ => own.keyOk (before ++ kel) e) := by
  induction kel generalizing before with
  | nil => cases e <;> simp [Own.right]
  | cons x xs ih => simp [Own.right, ih, Bool.and_assoc]

/-- Every history a server of today has is right by today's rules. -/
theorem right_today {s : State} (h : Reachable C skew judge s) :
    ∀ x, (first C skew judge).right [] (s.kel x) = true := by
  induction h with
  | refl => intro x; rfl
  | @tail t op _ ih =>
    intro x
    have grown : ∀ (i : Ident) (e : Event),
        (match e with
          | .ixn _ => true
          | _ => (first C skew judge).keyOk (t.kel i) e) = true →
        (first C skew judge).right [] (upd t.kel i (t.kel i ++ [e]) x) = true := by
      intro i e ok
      by_cases here : x = i
      · subst here
        rw [upd_same, right_snoc, ih x, List.nil_append, ok]; rfl
      · rw [upd_other _ _ here]; exact ih x
    cases op with
    | host e =>
      simp only [step, host]
      split
      · next ok =>
        have empty : t.kel e.pfx = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
        have := grown e.pfx (.icp e) (by simpa [first] using ok)
        simpa [empty] using this
      · exact ih x
    | rotate r =>
      simp only [step, rotate]
      split
      · next ok => simpa using grown r.pfx (.rot r) (by simpa [first] using ok)
      · exact ih x
    | admit now a =>
      simp only [step, admit]
      split
      · simpa [State.append] using grown a.signer (.ixn a) rfl
      · exact ih x

/-- **With today's rules alone nothing is different**: a server takes what it took,
    refuses what it refused, and comes to the same state. -/
theorem today_is_the_first_version {has : Has}
    (all : ∀ c, has.rules (version c) = some (first C skew judge))
    (one : ∀ v own, has.rules v = some own → own = first C skew judge)
    (some_ : ∃ v ∈ has.known, (has.rules v).isSome)
    {s : State} (h : Reachable C skew judge s) (op : Op) :
    serve version has s op = match (match op with
      | .host e => host C s e
      | .rotate r => rotate C s r
      | .admit now a => admit C skew judge now s a) with
      | some s' => .ok s'
      | none => .error .notRight := by
  have any : ∀ p : Own → Bool, has.some p = p (first C skew judge) := by
    intro p
    obtain ⟨v, hv, hs⟩ := some_
    obtain ⟨own, ho⟩ := Option.isSome_iff_exists.mp hs
    cases hp : p (first C skew judge) with
    | true =>
      refine List.any_eq_true.mpr ⟨v, hv, ?_⟩
      rw [ho, one v own ho]; simpa using hp
    | false =>
      refine Bool.eq_false_iff.mpr fun yes => ?_
      obtain ⟨w, _, hw⟩ := List.any_eq_true.mp yes
      cases hr : has.rules w with
      | none => simp [hr] at hw
      | some own' => rw [hr, one w own' hr] at hw; simp [hp] at hw
  have key : ∀ (gid : Option GroupId) (x : Ident) (e : Event),
      keyEvent version has s gid x e =
        if (first C skew judge).keyOk (s.kel x) e then .ok (State.with s x e)
        else .error .notRight := by
    intro gid x e
    unfold keyEvent
    simp only [any, group_today all, Option.bind_some, all]
    split <;> rfl
  cases op with
  | host e =>
    simp only [serve, key, host, first]
    split
    · next ok =>
      have empty : s.kel e.pfx = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
      simp [State.with, empty]
    · rfl
  | rotate r =>
    simp only [serve, key, rotate, first]
    split <;> rfl
  | admit now a =>
    have met : has.rules (metBy version (group C skew (s.chain a.gid)) a)
        = some (first C skew judge) := by
      unfold metBy; split <;> exact all _
    simp only [serve, group_today all, Option.bind_some, met, right_today h, Bool.or_true,
      Bool.and_true, admit]
    by_cases ok : Admissible C skew judge now s a
    · simp [first, ok]
    · simp [first, ok]

/-- And the application's version is read where it always was. -/
theorem app_version_today {has : Has}
    (all : ∀ c, has.rules (version c) = some (first C skew judge))
    (g : Group) (a : Action) (later : a.payload.isGenesis = false) :
    appVersion version has g a = some (g.judgedOn a).config.rules := by
  unfold appVersion
  split
  · next c k hp => simp [hp, Payload.isGenesis] at later
  · simp [all, first]

end

/-! ## Another kind of signature -/

section
variable {Kind : Type} (S : Scheme Kind) (C : Assumptions)

/-- A version keeps the promises: it takes every change to the key promised before,
    signed by that key, whatever its kind. -/
def KeepsPromises (own : Own) : Prop :=
  ∀ kel r, S.eventOk kel (.rot r) = true → tip C kel = some r.p → own.keyOk kel (.rot r) = true

theorem home_snoc {kel : List Event} {gid : GroupId} (h : home kel = some gid) (e : Event) :
    home (kel ++ [e]) = some gid := by
  cases kel with
  | nil => cases h
  | cons x xs => cases x <;> simp_all [home]

theorem tip_snoc (kel : List Event) (e : Event) : tip C (kel ++ [e]) = some (C.digest e) := by
  simp [tip]

/-- One change, to the key promised before. -/
theorem one_change {has : Has} {own : Own} {s : State} {g : Group} (keeps : KeepsPromises S C own)
    (x : Ident) {gid : GroupId} (of_ : home (s.kel x) = some gid) (founded : s.chain gid ≠ [])
    (hg : groupBy version has (s.chain gid) = some g)
    (force : has.rules (version g.config) = some own)
    {p : Digest} (tipped : tip C (s.kel x) = some p)
    (k : Key Kind) (promised : S.promiseOf (s.kel x) = some (S.commit k)) (next : Digest)
    (signs : ∀ m, ∃ sig, S.holds k m sig = true)
    (writable : ∀ v : Reveal Kind, ∃ body, S.reads body = some v) :
    ∃ r, serve version has s (.rotate r) = .ok (State.with s x (.rot r)) ∧
      S.keyOf (s.kel x ++ [.rot r]) = some k ∧
      S.promiseOf (s.kel x ++ [.rot r]) = some next := by
  obtain ⟨sig, signed⟩ := signs (.rotation x p next)
  obtain ⟨body, read⟩ := writable ⟨k, next, sig⟩
  have right : S.eventOk (s.kel x) (.rot ⟨x, p, body⟩) = true := by
    simp [Scheme.eventOk, read, promised, signed]
  refine ⟨⟨x, p, body⟩, ?_, ?_, ?_⟩
  · have ok := keeps _ _ right tipped
    have ne : ((Option.map s.chain (some gid)).getD []).isEmpty = false := by
      cases hc : s.chain gid with
      | nil => exact absurd hc founded
      | cons => simp [hc]
    simp only [serve, keyEvent, of_, ne, Bool.false_eq_true, if_false]
    simp only [Option.map_some, Option.getD_some, hg, Option.bind_some, force, ok, if_true]
  all_goals simp [Scheme.keyOf, Scheme.promiseOf, Scheme.standing, List.foldl_append, read]

/-- **Everybody goes on** in a group whose version keeps the promises, whatever kind
    of key it wants in force: whoever holds the key they promised comes, with two
    changes, to any key they like. No vote and nobody else is needed. -/
theorem everybody_goes_on {has : Has} {own : Own} {s : State} {g : Group}
    (keeps : KeepsPromises S C own)
    (x : Ident) {gid : GroupId} (of_ : home (s.kel x) = some gid) (founded : s.chain gid ≠ [])
    (hg : groupBy version has (s.chain gid) = some g)
    (force : has.rules (version g.config) = some own)
    {p : Digest} (tipped : tip C (s.kel x) = some p)
    (k wanted : Key Kind) (promised : S.promiseOf (s.kel x) = some (S.commit k))
    (signs : ∀ m, ∃ sig, S.holds k m sig = true)
    (signs' : ∀ m, ∃ sig, S.holds wanted m sig = true)
    (writable : ∀ v : Reveal Kind, ∃ body, S.reads body = some v) :
    ∃ r₁ s₁ r₂ s₂, serve version has s (.rotate r₁) = .ok s₁ ∧
      serve version has s₁ (.rotate r₂) = .ok s₂ ∧
      S.keyOf (s₂.kel x) = some wanted ∧ s₂.chain = s.chain := by
  obtain ⟨r₁, h₁, _, promised₁⟩ := one_change (version := version) S C keeps x of_ founded hg
    force tipped k promised (S.commit wanted) signs writable
  have kel₁ : (State.with s x (.rot r₁)).kel x = s.kel x ++ [.rot r₁] := by
    simp [State.with, upd_same]
  obtain ⟨r₂, h₂, key₂, _⟩ := one_change (version := version) (s := State.with s x (.rot r₁))
    S C keeps x (by rw [kel₁]; exact home_snoc of_ _) founded hg force
    (by rw [kel₁]; exact tip_snoc C _ _) wanted (by rw [kel₁]; exact promised₁)
    (S.commit wanted) signs' writable
  refine ⟨r₁, _, r₂, _, h₁, h₂, ?_, rfl⟩
  simpa [State.with, upd_same, kel₁] using key₂

/-- **Who is refused the key they promised is stuck**: no change of key of theirs is
    taken, whatever they sign. So such a version must not be adopted while anybody
    has promised a key it refuses. -/
theorem stuck {has : Has} {own : Own} {s : State} {g : Group}
    (x : Ident) {gid : GroupId} (of_ : home (s.kel x) = some gid) (founded : s.chain gid ≠ [])
    (hg : groupBy version has (s.chain gid) = some g)
    (force : has.rules (version g.config) = some own)
    (k : Key Kind) (promised : S.promiseOf (s.kel x) = some (S.commit k))
    (apart : ∀ k', S.commit k' = S.commit k → k' = k)
    (checked : ∀ kel r, own.keyOk kel (.rot r) = true → S.eventOk kel (.rot r) = true)
    (refused : ∀ kel r v, S.reads r.body = some v → v.key = k → own.keyOk kel (.rot r) = false)
    (r : Rotation) (mine : r.pfx = x) :
    serve version has s (.rotate r) = .error .notRight := by
  subst mine
  have no : own.keyOk (s.kel r.pfx) (.rot r) = false := by
    refine Bool.eq_false_iff.mpr fun yes => ?_
    have ok := checked _ _ yes
    simp only [Scheme.eventOk] at ok
    split at ok
    · next v read =>
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
      rw [promised] at same
      exact absurd yes (Bool.eq_false_iff.mp
        (refused _ r v read (apart _ (Option.some.inj same).symm)))
    · cases ok
  have ne : ((Option.map s.chain (some gid)).getD []).isEmpty = false := by
    cases hc : s.chain gid with
    | nil => exact absurd hc founded
    | cons => simp [hc]
  simp only [serve, keyEvent, of_, ne, Bool.false_eq_true, if_false]
  simp only [Option.map_some, Option.getD_some, hg, Option.bind_some, force, no,
    Bool.false_eq_true, if_false]

end

end KelGroups.Sovereign.OwnRules
