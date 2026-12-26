/-
  KelGroups.Sovereign.Kinds — keys of more than one kind. The rules of the
  other modules take the validity of an inception, of a rotation and of a
  signature as given. Here they are spelled out: each key has a kind, each
  kind has its own check of signatures, and a member changes the key, and so
  the kind, by an ordinary rotation to the key promised before. No kind is
  named.
-/
import KelGroups.Sovereign.NeverStalls
import KelGroups.Sovereign.Theorems

namespace KelGroups.Sovereign

open KERI.Crypto

/-- A public key: of some kind, with whatever that kind holds. -/
structure Key (Kind : Type) where
  kind : Kind
  material : Nat
  deriving DecidableEq, Repr

/-- What a signature is over: the thing signed, without its signature. -/
inductive Signed where
  | inception (pfx : Ident) (group : Option GroupId) (intro : Option Digest) (next : Digest)
  | rotation (pfx : Ident) (p : Digest) (next : Digest)
  | action (signer : Ident) (gid : GroupId) (p : Digest) (payload : Payload)
      (prev : Option Digest) (time : Nat)

/-- What an inception or a rotation holds: the key it puts in force, the digest
    promising the next one, and the signature of the key it puts in force. -/
structure Reveal (Kind : Type) where
  key : Key Kind
  next : Digest
  sig : Signature

/-- The kinds of key a group's members use. -/
structure Scheme (Kind : Type) where
  /-- The check of signatures, one for each kind. -/
  check : Kind → Nat → Signed → Signature → Bool
  /-- What the body of an inception or a rotation holds. -/
  reads : Nat → Option (Reveal Kind)
  /-- The digest that promises a key. -/
  commit : Key Kind → Digest

section
variable {Kind : Type} (S : Scheme Kind)

/-- The signature holds for this key, checked as its kind requires. -/
def Scheme.holds (k : Key Kind) (m : Signed) (sig : Signature) : Bool :=
  S.check k.kind k.material m sig

/-- What the latest inception or rotation of a history holds. -/
def Scheme.standing (kel : List Event) : Option (Reveal Kind) :=
  kel.foldl (fun held e =>
    match e with
    | .icp i => S.reads i.body
    | .rot r => S.reads r.body
    | .ixn _ => held) none

/-- The key in force after a history. -/
def Scheme.keyOf (kel : List Event) : Option (Key Kind) := (S.standing kel).map (·.key)

/-- The digest of the key a history has promised to use next. -/
def Scheme.promiseOf (kel : List Event) : Option Digest := (S.standing kel).map (·.next)

/-- Whether an event is right where it stands, after `before`: an inception by
    its own key; a rotation to the key promised before, signed by that key; an
    action signed by the key in force. -/
def Scheme.eventOk (before : List Event) : Event → Bool
  | .icp i =>
    before.isEmpty &&
      match S.reads i.body with
      | some v => S.holds v.key (.inception i.pfx i.group i.intro v.next) v.sig
      | none => false
  | .rot r =>
    match S.reads r.body with
    | some v =>
      S.promiseOf before == some (S.commit v.key) &&
        S.holds v.key (.rotation r.pfx r.p v.next) v.sig
    | none => false
  | .ixn a =>
    match S.keyOf before with
    | some k => S.holds k (.action a.signer a.gid a.p a.payload a.prev a.time) a.sig
    | none => false

/-- Every event of `kel` is right where it stands after `before`. -/
def Scheme.verifiedFrom (before : List Event) : List Event → Bool
  | [] => true
  | e :: es => S.eventOk before e && Scheme.verifiedFrom (before ++ [e]) es

/-- A history checked from its first event on. -/
def Scheme.verified (kel : List Event) : Bool := S.verifiedFrom [] kel

/-- The assumptions of the rules, with KERI's validity of inceptions and
    rotations spelled out for these keys. -/
def Scheme.over (C : Assumptions) : Assumptions :=
  { C with
    icpOk := fun i => C.icpOk i && S.eventOk [] (.icp i)
    rotOk := fun kel r => S.eventOk kel (.rot r)
    icp_unique := fun e e' h h' =>
      C.icp_unique e e' (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h').1
    icp_no_self := fun e h => C.icp_no_self e (Bool.and_eq_true_iff.mp h).1 }

/-- The same, with the signature of an action checked against the key in force
    in its signer's history as the server has it. -/
def Scheme.at (C : Assumptions) (s : State) : Assumptions :=
  { S.over C with sigOk := fun a => S.eventOk (s.kel a.signer) (.ixn a) }

/-- One operation of a server that checks keys of these kinds. -/
def Scheme.step (C : Assumptions) (skew : Nat) (judge : Judge) (s : State) (op : Op) :
    State :=
  KelGroups.Sovereign.step (S.at C s) skew judge s op

/-- The states such a server gets to from nothing. -/
inductive Scheme.Run (C : Assumptions) (skew : Nat) (judge : Judge) : State → Prop
  | empty : Run C skew judge State.empty
  | step {s : State} (op : Op) : Run C skew judge s → Run C skew judge (S.step C skew judge s op)

/-! ## Histories stay right -/

theorem verifiedFrom_snoc (before kel : List Event) (e : Event) :
    S.verifiedFrom before (kel ++ [e]) =
      (S.verifiedFrom before kel && S.eventOk (before ++ kel) e) := by
  induction kel generalizing before with
  | nil => simp [Scheme.verifiedFrom]
  | cons x xs ih =>
    simp [Scheme.verifiedFrom, ih, Bool.and_assoc]

theorem verified_snoc (kel : List Event) (e : Event) :
    S.verified (kel ++ [e]) = (S.verified kel && S.eventOk kel e) := by
  simp [Scheme.verified, verifiedFrom_snoc]

/-- Whatever such a server gets to, the rules of the other modules reach too,
    with any signature taken: what they say of every group holds here. -/
theorem run_reachable {C : Assumptions} {skew : Nat} {judge : Judge} {s : State}
    (h : S.Run C skew judge s) :
    Reachable { S.over C with sigOk := fun _ => true } skew judge s := by
  induction h with
  | empty => exact .refl _
  | @step s op _ ih =>
    cases op with
    | host e => exact Steps.tail (.host e) ih
    | rotate r => exact Steps.tail (.rotate r) ih
    | admit now a =>
      show Reachable _ skew judge (KelGroups.Sovereign.step (S.at C s) skew judge s (.admit now a))
      simp only [KelGroups.Sovereign.step, admit]
      by_cases ok : Admissible (S.at C s) skew judge now s a
      · rw [if_pos ok, Option.getD_some]
        have any : Admissible { S.over C with sigOk := fun _ => true } skew judge now s a :=
          ⟨rfl, ok.2⟩
        have taken := Steps.tail (C := { S.over C with sigOk := fun _ => true })
          (.admit now a) ih
        simpa only [KelGroups.Sovereign.step, admit, if_pos any, Option.getD_some]
          using taken
      · rw [if_neg ok]; exact ih

/-- Everything a server has recorded stays right, whatever keys and kinds its
    members have moved to since: each event of each history checks against the
    key that was in force where it stands. -/
theorem everything_stays_valid {C : Assumptions} {skew : Nat} {judge : Judge} {s : State}
    (h : S.Run C skew judge s) : ∀ x, S.verified (s.kel x) = true := by
  induction h with
  | empty => intro x; rfl
  | @step s op _ ih =>
    intro x
    have grown : ∀ (i : Ident) (e : Event), S.eventOk (s.kel i) e = true →
        S.verified (upd s.kel i (s.kel i ++ [e]) x) = true := by
      intro i e ok
      by_cases here : x = i
      · subst here
        rw [upd_same, verified_snoc, ih x, ok]; rfl
      · rw [upd_other _ _ here]; exact ih x
    cases op with
    | host e =>
      simp only [Scheme.step, KelGroups.Sovereign.step, host]
      split
      · rename_i ok
        rw [Option.getD_some]
        obtain ⟨fresh, valid⟩ := Bool.and_eq_true_iff.mp ok
        have nothing : s.kel e.pfx = [] := List.isEmpty_iff.mp fresh
        have right : S.eventOk (s.kel e.pfx) (.icp e) = true := by
          rw [nothing]; exact (Bool.and_eq_true_iff.mp valid).2
        simpa only [nothing, List.nil_append] using grown e.pfx (.icp e) right
      · exact ih x
    | rotate r =>
      simp only [Scheme.step, KelGroups.Sovereign.step, rotate]
      split
      · rename_i ok
        rw [Option.getD_some]
        exact grown r.pfx (.rot r) (Bool.and_eq_true_iff.mp ok).1
      · exact ih x
    | admit now a =>
      simp only [Scheme.step, KelGroups.Sovereign.step, admit]
      split
      · rename_i ok
        rw [Option.getD_some]
        exact grown a.signer (.ixn a) ok.1
      · exact ih x

/-- An event of a history that checks out is right where it stands. -/
theorem right_where_it_stands {C : Assumptions} {skew : Nat} {judge : Judge} {s : State}
    (h : S.Run C skew judge s) (x : Ident) (before after : List Event) (e : Event)
    (there : s.kel x = before ++ e :: after) : S.eventOk before e = true := by
  have whole : ∀ (b kel : List Event), S.verifiedFrom b kel = true →
      ∀ pre e post, kel = pre ++ e :: post → S.eventOk (b ++ pre) e = true := by
    intro b kel
    induction kel generalizing b with
    | nil => intro _ pre e post split; cases pre <;> cases split
    | cons y ys ih =>
      intro ok pre e post split
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
      cases pre with
      | nil =>
        cases split
        simpa using first
      | cons z zs =>
        cases split
        simpa using ih (b ++ [y]) rest zs e post rfl
  simpa using whole [] (s.kel x) (everything_stays_valid S h x) before e after there

/-- Nothing is recorded unsigned: a first key and a new key have signed their
    own event, and an action is signed by the key in force where it stands. -/
theorem nothing_is_taken_unsigned {C : Assumptions} {skew : Nat} {judge : Judge}
    {s : State} (h : S.Run C skew judge s) (x : Ident) (before after : List Event)
    (e : Event) (there : s.kel x = before ++ e :: after) :
    match e with
    | .icp i => ∃ v, S.reads i.body = some v ∧
        S.holds v.key (.inception i.pfx i.group i.intro v.next) v.sig = true
    | .rot r => ∃ v, S.reads r.body = some v ∧
        S.holds v.key (.rotation r.pfx r.p v.next) v.sig = true
    | .ixn a => ∃ k, S.keyOf before = some k ∧
        S.holds k (.action a.signer a.gid a.p a.payload a.prev a.time) a.sig = true := by
  have ok := right_where_it_stands S h x before after e there
  cases e with
  | icp i =>
    simp only [Scheme.eventOk] at ok
    obtain ⟨_, signed⟩ := Bool.and_eq_true_iff.mp ok
    split at signed
    · rename_i v read; exact ⟨v, read, signed⟩
    · cases signed
  | rot r =>
    simp only [Scheme.eventOk] at ok
    split at ok
    · rename_i v read; exact ⟨v, read, (Bool.and_eq_true_iff.mp ok).2⟩
    · cases ok
  | ixn a =>
    simp only [Scheme.eventOk] at ok
    split at ok
    · rename_i k held; exact ⟨k, held, ok⟩
    · cases ok

/-- Each key a member has moved to was promised, by its digest, in the history
    as it stood before the move. -/
theorem every_key_was_promised {C : Assumptions} {skew : Nat} {judge : Judge} {s : State}
    (h : S.Run C skew judge s) (x : Ident) (before after : List Event) (r : Rotation)
    (there : s.kel x = before ++ .rot r :: after) :
    ∃ v, S.reads r.body = some v ∧ S.promiseOf before = some (S.commit v.key) := by
  have ok := right_where_it_stands S h x before after (.rot r) there
  unfold Scheme.eventOk at ok
  split at ok
  case h_2 r' come =>
    cases come
    split at ok
    · rename_i v read
      exact ⟨v, read, beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1⟩
    · cases ok
  case h_1 i come => cases come
  case h_3 a come => cases come

/-! ## Moving -/

/-- A change of key, to whatever kind, is the member's own: no group's record
    changes, so no group's state does, and no one else's history. -/
theorem a_move_changes_no_group {C : Assumptions} {s s' : State} {r : Rotation}
    (moved : rotate (S.over C) s r = some s') :
    s'.chain = s.chain ∧ s'.kel r.pfx = s.kel r.pfx ++ [.rot r] ∧
      ∀ x ≠ r.pfx, s'.kel x = s.kel x := by
  obtain ⟨own, others, chains⟩ := rotate_effect _ _ _ _ moved
  exact ⟨chains, own, others⟩

/-- Whoever promised a key, of any kind, can move to it: the rotation is taken,
    and that key is then the one in force. -/
theorem a_member_moves_to_the_promised_key {C : Assumptions} {s : State}
    (x : Ident) (p : Digest) (tipped : tip (S.over C) (s.kel x) = some p)
    (k : Key Kind) (promised : S.promiseOf (s.kel x) = some (S.commit k))
    (next : Digest) (signs : ∀ m, ∃ sig, S.holds k m sig = true)
    (writable : ∀ v : Reveal Kind, ∃ body, S.reads body = some v) :
    ∃ r s', r.pfx = x ∧ rotate (S.over C) s r = some s' ∧
      S.keyOf (s'.kel x) = some k ∧ S.promiseOf (s'.kel x) = some next := by
  obtain ⟨sig, signed⟩ := signs (.rotation x p next)
  obtain ⟨body, read⟩ := writable ⟨k, next, sig⟩
  have right : S.eventOk (s.kel x) (.rot ⟨x, p, body⟩) = true := by
    simp [Scheme.eventOk, read, promised, signed]
  have taken : rotate (S.over C) s ⟨x, p, body⟩ =
      some { s with kel := upd s.kel x (s.kel x ++ [.rot ⟨x, p, body⟩]) } := by
    have both : ((S.over C).rotOk (s.kel x) ⟨x, p, body⟩ &&
        tip (S.over C) (s.kel x) == some p) = true := by
      rw [tipped]; simpa [Scheme.over] using right
    exact if_pos both
  refine ⟨_, _, rfl, taken, ?_, ?_⟩ <;>
    simp [Scheme.keyOf, Scheme.promiseOf, Scheme.standing, upd_same,
      List.foldl_append, read]

/-- A member acts with their own key, of whatever kind it is, whether or not
    anyone else has moved: what the group rules allow them is admitted. -/
theorem each_acts_with_their_own_key {C : Assumptions} {skew : Nat} {judge : Judge}
    {s : State} (h : S.Run C skew judge s) (m : Ident) (k : Key Kind)
    (held : S.keyOf (s.kel m) = some k) (signs : ∀ msg, ∃ sig, S.holds k msg sig = true)
    (gid : GroupId) (t : Nat) (payload : Payload)
    (hng : payload.isGenesis = false) (happ : ∀ d, payload ≠ .app d)
    (ht : (group (S.over C) skew (s.chain gid)).last ≤ t)
    (hm : m ∈ (advance (group (S.over C) skew (s.chain gid)) t).1.members)
    (allowed : ∀ a : Action, a.signer = m → a.payload = payload → a.time = t →
      membershipOk skew (madeFor s gid)
        (((group (S.over C) skew (s.chain gid)).judgedOn a).see m t) a = true) :
    ∃ (a : Action) (s' : State), a.signer = m ∧ a.gid = gid ∧ a.time = t ∧
      a.payload = payload ∧ admit (S.at C s) skew judge t s a = some s' := by
  have recorded := inv_reachable _ (run_reachable S h)
  have same : Inv (S.at C s) skew s :=
    ⟨recorded.kel_line, recorded.chain_line, recorded.chain_gid, recorded.chain_in_kel,
      recorded.sound, recorded.homes, recorded.signers, recorded.founder, recorded.ids,
      recorded.ids_nodup, recorded.approvals, recorded.last, recorded.times⟩
  have works : KeyWorks (S.at C s) m := by
    intro g p pl prev time
    obtain ⟨sig, ok⟩ := signs (.action m g p pl prev time)
    refine ⟨sig, ?_⟩
    show S.eventOk (s.kel m) (.ixn ⟨m, g, p, pl, prev, time, sig⟩) = true
    simp [Scheme.eventOk, held, ok]
  by_cases come : payload.isCome = true
  · -- a coming is judged where the last action left the group: time does not run
    have member : m ∈ (group (S.over C) skew (s.chain gid)).members :=
      (later_advance _ t).members m hm
    have hosted := same.hosted (S.at C s) member
    obtain ⟨e, last⟩ : ∃ e, (s.kel m).getLast? = some e :=
      ⟨_, List.getLast?_eq_some_getLast hosted⟩
    obtain ⟨sig, signed⟩ :=
      works gid (C.digest e) payload (head (S.at C s) (s.chain gid)) t
    let a : Action := ⟨m, gid, C.digest e, payload, head (S.at C s) (s.chain gid), t, sig⟩
    have taken : Admissible (S.at C s) skew judge t s a := by
      refine ⟨signed, ?_, rfl, fun h => ?_, ?_⟩
      · show tip (S.at C s) (s.kel m) = some (C.digest e)
        simp [tip, last]
        rfl
      · rw [show a.payload = payload from rfl, hng] at h; cases h
      · have judged : (group (S.at C s) skew (s.chain gid)).judgedOn a =
            group (S.over C) skew (s.chain gid) := by
          simp [Group.judgedOn, a, come]
          rfl
        have ok := allowed a rfl rfl rfl
        have app : appOk judge (s.chain gid) a = true := by
          unfold appOk
          split
          · rename_i d hd; exact absurd hd (happ d)
          · rfl
        have inside : (group (S.over C) skew (s.chain gid)).members.contains m = true :=
          List.contains_iff_mem.mpr member
        have free : fresh skew t (group (S.over C) skew (s.chain gid)).last t = true := by
          simp [fresh, ht]
        have judged' : (group (S.over C) skew (s.chain gid)).judgedOn a =
            group (S.over C) skew (s.chain gid) := by
          simp [Group.judgedOn, a, come]
        rw [judged'] at ok
        unfold groupOk
        rw [show (group (S.at C s) skew (s.chain a.gid)).judgedOn a =
          group (S.over C) skew (s.chain gid) from judged]
        show (fresh skew t (group (S.over C) skew (s.chain gid)).last t &&
          (payload.isGenesis ||
            (group (S.over C) skew (s.chain gid)).members.contains m) &&
          membershipOk skew (madeFor s gid)
            ((group (S.over C) skew (s.chain gid)).see m t) a &&
          appOk judge (s.chain gid) a) = true
        rw [free, inside, ok, app, hng]
        rfl
    exact ⟨a, s.append a, rfl, rfl, rfl, rfl, if_pos taken⟩
  · have other : payload.isCome = false := by simpa using come
    obtain ⟨a, s', hs, hg, htime, hp, taken, _⟩ :=
      own_action (S.at C s) same works gid t payload hng other happ ht hm (fun a hs hp => by
        -- as judged at this time
        have ok := allowed { a with time := t } hs hp rfl
        have here : (group (S.over C) skew (s.chain gid)).judgedOn { a with time := t } =
            (advance (group (S.over C) skew (s.chain gid)) t).1 := by
          simp [Group.judgedOn, hp, other]
        rw [here] at ok
        -- the rules read who signs and what, not when
        have timeless : ∀ g : Group,
            membershipOk skew (madeFor s gid) g { a with time := t } =
              membershipOk skew (madeFor s gid) g a := by
          intro g
          unfold membershipOk direct
          cases a.payload <;> rfl
        rw [timeless] at ok
        exact ok)
    exact ⟨a, s', hs, hg, htime, hp, taken⟩

/-! ## The group reads no key -/

/-- The group is made of who signed what, when, and the name of each action.
    No key, kind or signature is read: two records that agree on those are the
    same group. -/
theorem the_group_reads_no_key (idOf idOf' : Action → Digest) (skew : Nat)
    (chain chain' : List Action)
    (same : chain.map (fun a => (a.signer, a.time, a.payload, idOf a)) =
      chain'.map (fun a => (a.signer, a.time, a.payload, idOf' a))) :
    replay idOf skew chain = replay idOf' skew chain' := by
  have one : ∀ (g : Group) (a a' : Action), a.signer = a'.signer → a.time = a'.time →
      a.payload = a'.payload → idOf a = idOf' a' →
      (g.step idOf skew a).group = (g.step idOf' skew a').group := by
    intro g a a' signer time payload name
    by_cases come : a.payload.isCome = true
    · obtain ⟨to, key, coming⟩ := is_come come
      have coming' : a'.payload = .come to key := payload ▸ coming
      simp only [Group.step, coming, coming', signer, time]
    · have other : a.payload.isCome = false := by simpa using come
      rw [step_group _ _ _ _ other, step_group _ _ _ _ (payload ▸ other)]
      simp only [Group.ready, direct, signer, time, payload, name]
  have fold : ∀ (l l' : List Action) (g : Group),
      l.map (fun a => (a.signer, a.time, a.payload, idOf a)) =
        l'.map (fun a => (a.signer, a.time, a.payload, idOf' a)) →
      l.foldl (fun g a => (g.step idOf skew a).group) g =
        l'.foldl (fun g a => (g.step idOf' skew a).group) g := by
    intro l
    induction l with
    | nil =>
      intro l' g e
      cases l' with
      | nil => rfl
      | cons _ _ => cases e
    | cons a l ih =>
      intro l' g e
      cases l' with
      | nil => cases e
      | cons a' l' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨signer, time, payload, name⟩, rest⟩ := e
        simp only [List.foldl_cons, one g a a' signer time payload name]
        exact ih l' _ rest
  exact fold chain chain' _ same

/-- Nor do the conditions of admission beyond the signature itself. -/
theorem the_rules_read_no_key (skew : Nat) (ours : Ident → Bool) (judge : Judge)
    (now : Nat) (chain : List Action) (g : Group) (a : Action) (p : Digest)
    (sig : Signature) (blind : judge chain a = judge chain { a with p := p, sig := sig }) :
    groupOk skew ours judge now chain g a =
      groupOk skew ours judge now chain g { a with p := p, sig := sig } := by
  unfold groupOk membershipOk appOk Group.judgedOn
  cases e : a.payload <;> simp_all [direct, Payload.isCome]

end

end KelGroups.Sovereign
