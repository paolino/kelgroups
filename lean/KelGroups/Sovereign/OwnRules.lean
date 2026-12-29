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
  * A new identity and a change of key are in no order with the group's actions that
    anybody has signed. So they are judged where the signed histories say: the first
    key of a member by the version that meets the action adding them, that of a
    founder by the version the founding action names, and a change of key by the
    version that meets the next action of whoever made it. The verdict is the same on
    every copy (`the_keys_of_a_copy_are_judged_the_same`).
  * What is recorded cannot be undone, so a server records a change of key only when
    the version in force in its owner's group takes it, and before the group is
    founded the oldest version. This is a check on arrival and no copy is judged by
    it. With it nobody is ever locked out (`nobody_is_locked_out`), when each newer
    version takes the changes the older ones take. An inception that some version
    takes is recorded: whoever made it can wait for that version, or make another.
  * What a group is at a later time is said by the version it has: a program
    without it shows nothing (`shown`).

  A version that wants another kind of key has to go on taking a change to the key
  promised before, signed by that key whatever its kind. Then every member goes on,
  with two changes of key (`everybody_goes_on`). One that does not leaves the member
  out for as long as it is in force (`stuck`): for ever, when nobody else can vote.

  That the versions never go back is a condition on each of them (`never_back`,
  `app_never_back`): today's rules take settings with any number in them, so whatever
  setting comes to hold the version, the rules that first read it also have to refuse
  a lower one.
-/
import KelGroups.Sovereign.Kinds

namespace KelGroups.Sovereign.OwnRules

open KERI.Crypto

/-- One version of the group's own rules. -/
structure Own where
  /-- Whether an inception or a change of key is right after a history. -/
  keyOk : List Event → Event → Bool
  /-- Whether an action is signed as it should be after its signer's history. -/
  signed : List Event → Action → Bool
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
  /-- Their numbers, the oldest first. -/
  known : List Nat

/-- Some version one has says so. -/
def Has.some (has : Has) (p : Own → Bool) : Bool :=
  has.known.any fun v => (has.rules v).any p

/-- Why something is not taken, as a person is told. -/
inductive Stop where
  /-- The version in force is not among those one has. -/
  | newer
  /-- A version one has takes this key, but not the one in force: after a vote, or,
      before the group is founded, by founding it with a first key of that kind. -/
  | notYet
  /-- No version one has takes this key: it is false, or of a kind they do not know. -/
  | unknown
  | notRight
  deriving DecidableEq, Repr

/-- The changes of key since the last action are right, each where it stands. The
    inception is judged elsewhere. -/
def Own.lately (own : Own) (before : List Event) (ok : Bool) : List Event → Bool
  | [] => ok
  | .rot r :: rest => own.lately (before ++ [.rot r]) (ok && own.keyOk before (.rot r)) rest
  | e :: rest => own.lately (before ++ [e]) true rest

/-- A history starts with a key this version takes. -/
def Own.starts (own : Own) : List Event → Bool
  | e :: _ => own.keyOk [] e
  | [] => false

/-- What a version asks of the keys behind an action, `before` being what its signer
    had signed until then: the signature, the changes of key since the action before,
    and the first key of whoever founds the group or is added to it. -/
def Own.keysOk (own : Own) (kel : Ident → List Event) (before : List Event) (a : Action) :
    Bool :=
  own.signed before a && own.lately [] true before &&
    match a.payload with
    | .genesis _ _ => own.starts before
    | .add x => own.starts (kel x)
    | _ => true

/-- The same, of an action found in its signer's history. -/
def Own.placed (own : Own) (kel : Ident → List Event) (a : Action) : Bool :=
  (List.range (kel a.signer).length).any fun n =>
    (kel a.signer)[n]? == some (.ixn a) && own.keysOk kel ((kel a.signer).take n) a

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

/-- Whether the keys behind a chain are right, by the histories of who signed it and
    nothing else. -/
def judged (has : Has) (kel : Ident → List Event) (g : Group) : List Action → Bool
  | [] => true
  | a :: rest =>
    match has.rules (metBy version g a) with
    | none => false
    | some own => own.placed kel a && judged has kel (own.step g a).group rest

/-- Every inception and change of key of a history is taken by some version. -/
def Has.records (has : Has) (before : List Event) : List Event → Bool
  | [] => true
  | .ixn a :: rest => has.records (before ++ [.ixn a]) rest
  | e :: rest => has.some (·.keyOk before e) && has.records (before ++ [e]) rest

/-- The server with one more event in someone's history. -/
def State.with (s : State) (x : Ident) (e : Event) : State :=
  { s with kel := upd s.kel x (s.kel x ++ [e]) }

/-- The chain of the group an identity is for, empty when it is not here. -/
def ownChain (s : State) (x : Ident) : List Action :=
  ((home (s.kel x)).map s.chain).getD []

/-- The version a change of key has to meet on arrival: the one in force in the group,
    and the oldest before the group is founded. -/
def inForce (has : Has) (chain : List Action) : Option Own :=
  if chain.isEmpty then has.known.head?.bind has.rules
  else (groupBy version has chain).bind fun g => has.rules (version g.config)

/-- An inception or a change of key of `x`, that must also meet this version, if one is
    named. -/
def keyEvent (has : Has) (also : Option (Option Own)) (s : State) (x : Ident) (e : Event) :
    Except Stop State :=
  if has.some (·.keyOk (s.kel x) e) then
    match also with
    | none => .ok (State.with s x e)
    | some none => .error .newer
    | some (some own) =>
      if own.keyOk (s.kel x) e then .ok (State.with s x e) else .error .notYet
  else .error .unknown

/-- What a recorded inception or change of key has met. -/
theorem keyEvent_ok {has : Has} {also : Option (Option Own)} {s s' : State} {x : Ident}
    {e : Event} (h : keyEvent has also s x e = .ok s') :
    s' = State.with s x e ∧ has.some (·.keyOk (s.kel x) e) = true ∧
      ∀ own, also = some own → ∃ o, own = some o ∧ o.keyOk (s.kel x) e = true := by
  unfold keyEvent at h
  split at h
  · next ok =>
    split at h
    · cases h; exact ⟨rfl, ok, by simp⟩
    · cases h
    · next own =>
      split at h
      · next ok' => cases h; exact ⟨rfl, ok, by simpa using ok'⟩
      · cases h
  · cases h

/-- One operation of a server that has these versions. -/
def serve (has : Has) (s : State) : Op → Except Stop State
  | .host e => keyEvent has none s e.pfx (.icp e)
  | .rotate r =>
    keyEvent has (some (inForce version has (ownChain s r.pfx))) s r.pfx (.rot r)
  | .admit now a =>
    if a.payload.isGenesis && !(s.chain a.gid).isEmpty then .error .notRight else
    match (groupBy version has (s.chain a.gid)).bind fun g =>
        has.rules (metBy version g a) with
    | none => .error .newer
    | some own =>
      if own.keysOk s.kel (s.kel a.signer) a && own.takes s now a
      then .ok (s.append a) else .error .notRight

/-- The states such a server gets to from nothing. -/
inductive Served (has : Has) : State → Prop
  | empty : Served has State.empty
  | step {s s' : State} (op : Op) : Served has s → serve version has s op = .ok s' →
      Served has s'

end

/-- The newer has every version of the older, unchanged. -/
structure Extends (newer older : Has) : Prop where
  rules : ∀ v own, older.rules v = some own → newer.rules v = some own
  known : ∀ v ∈ older.known, v ∈ newer.known
  oldest : ∀ v, older.known.head? = some v → newer.known.head? = some v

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
  simp [serve, hg, met, h, later]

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
  have force : ∀ (chain : List Action) (own : Own),
      inForce version older chain = some own → inForce version newer chain = some own := by
    intro chain own hf
    unfold inForce at hf ⊢
    split at hf
    · next empty =>
      rw [if_pos empty]
      obtain ⟨v, hv, ho⟩ := Option.bind_eq_some_iff.mp hf
      simp [h.oldest v hv, h.rules _ _ ho]
    · next founded =>
      rw [if_neg founded]
      obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp hf
      simp [past_does_not_move h hg, h.rules _ _ ho]
  cases op with
  | host e =>
    have taken : keyEvent older none s e.pfx (.icp e) = .ok s' := by simpa only [serve] using taken
    obtain ⟨rfl, ok, _⟩ := keyEvent_ok taken
    simp only [serve, keyEvent, some_extends h ok, if_true]
  | rotate r =>
    obtain ⟨rfl, ok, also⟩ := keyEvent_ok taken
    obtain ⟨o, ho, ok'⟩ := also _ rfl
    simp only [serve, keyEvent, some_extends h ok, if_true, force _ _ ho, ok']
  | admit now a =>
    unfold serve at taken ⊢
    simp only at taken ⊢
    split at taken
    · cases taken
    · next first_ =>
      rw [if_neg first_]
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
  by_cases again : act.payload.isGenesis && !(s.chain act.gid).isEmpty
  · exact .inr (.inr (by simp only [serve, again, if_true]))
  cases ho : (groupBy version a (s.chain act.gid)).bind fun g =>
      a.rules (metBy version g act) with
  | none => exact .inl (by simp only [serve, again, ho]; rfl)
  | some own =>
    cases ho' : (groupBy version b (s.chain act.gid)).bind fun g =>
        b.rules (metBy version g act) with
    | none => exact .inr (.inl (by simp only [serve, again, ho']; rfl))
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

theorem metBy_member {g : Group} {a : Action} (no : a.payload.isGenesis = false) :
    metBy version g a = version g.config := by
  unfold metBy; split
  · next hp => simp [hp, Payload.isGenesis] at no
  · rfl

/-- **The version never goes back** once a group is founded, when no version's step
    brings an older one in a group where it is in force. -/
theorem never_back {has : Has}
    (onward : ∀ v own, has.rules v = some own → ∀ g a, version g.config = v →
      a.payload.isGenesis = false → version g.config ≤ version (own.step g a).group.config) :
    ∀ (rest : List Action) (g : Group) {last : Group},
      (∀ a ∈ rest, a.payload.isGenesis = false) →
      follow version has g rest = some last → version g.config ≤ version last.config
  | [], _, _, _, hf => by cases hf; exact Nat.le_refl _
  | a :: rest, g, last, once, hf => by
    obtain ⟨own, ho, hr⟩ := Option.bind_eq_some_iff.mp hf
    have no := once a List.mem_cons_self
    exact Nat.le_trans (onward _ own ho g a (metBy_member no).symm no)
      (never_back onward rest _ (fun b hb => once b (List.mem_cons_of_mem _ hb)) hr)

/-- A version in which the application's version does not go back either, between the
    group as it was, the one an action is judged on and what the action leaves. -/
structure AppOnward (own : Own) : Prop where
  judged : ∀ g a, g.config.rules ≤ (own.judgedOn g a).config.rules
  left : ∀ g a, a.payload.isGenesis = false →
    (own.judgedOn g a).config.rules ≤ (own.step g a).group.config.rules

/-- **Nor does the application's version**, from one action to the next, when no
    version of the own rules brings it back. -/
theorem app_never_back {has : Has} (onward : ∀ v own, has.rules v = some own → AppOnward own)
    {g : Group} {a b : Action} {own : Own} {m n : Nat}
    (ha : a.payload.isGenesis = false) (hb : b.payload.isGenesis = false)
    (force : has.rules (version g.config) = some own)
    (hm : appVersion version has g a = some m)
    (hn : appVersion version has (own.step g a).group b = some n) : m ≤ n := by
  have read : ∀ (g : Group) (c : Action), c.payload.isGenesis = false →
      appVersion version has g c
        = (has.rules (version g.config)).map fun own => (own.judgedOn g c).config.rules := by
    intro g c hc
    unfold appVersion
    split
    · next hp => simp [hp, Payload.isGenesis] at hc
    · rfl
  rw [read _ _ ha, force] at hm
  rw [read _ _ hb] at hn
  obtain ⟨own', ho', rfl⟩ := Option.map_eq_some_iff.mp hn
  cases hm
  exact Nat.le_trans ((onward _ _ force).left g a ha) ((onward _ _ ho').judged _ b)

/-! ## The verdict on the keys is in the signed histories -/

theorem lately_snoc (own : Own) (e : Event) : ∀ (kel before : List Event) (ok : Bool),
    own.lately before ok (kel ++ [e]) =
      match e with
      | .rot r => own.lately before ok kel && own.keyOk (before ++ kel) (.rot r)
      | _ => true
  | [], before, ok => by cases e <;> simp [Own.lately]
  | x :: xs, before, ok => by
    cases x <;> simp only [List.cons_append, Own.lately, lately_snoc own e xs] <;>
      cases e <;> simp

theorem records_snoc (has : Has) (e : Event) : ∀ (kel before : List Event),
    has.records before (kel ++ [e]) = (has.records before kel &&
      match e with
      | .ixn _ => true
      | _ => has.some (·.keyOk (before ++ kel) e))
  | [], before => by cases e <;> simp [Has.records]
  | x :: xs, before => by
    cases x <;> simp only [List.cons_append, Has.records, records_snoc has e xs] <;>
      cases e <;> simp [Bool.and_assoc]

theorem starts_append (own : Own) {kel : List Event} (more : List Event)
    (h : own.starts kel = true) : own.starts (kel ++ more) = true := by
  cases kel with
  | nil => cases h
  | cons => exact h

theorem keysOk_grows (own : Own) {kel kel' : Ident → List Event}
    (grown : ∀ x, ∃ more, kel' x = kel x ++ more) {before : List Event} {a : Action}
    (h : own.keysOk kel before a = true) : own.keysOk kel' before a = true := by
  unfold Own.keysOk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · exact h
  · next x _ => obtain ⟨more, hx⟩ := grown x; rw [hx]; exact starts_append own more h
  · rfl

theorem placed_grows (own : Own) {kel kel' : Ident → List Event}
    (grown : ∀ x, ∃ more, kel' x = kel x ++ more) {a : Action}
    (h : own.placed kel a = true) : own.placed kel' a = true := by
  obtain ⟨n, hn, h⟩ := List.any_eq_true.mp h
  obtain ⟨more, hx⟩ := grown a.signer
  have hn := List.mem_range.mp hn
  obtain ⟨there, ok⟩ := Bool.and_eq_true_iff.mp h
  refine List.any_eq_true.mpr ⟨n, List.mem_range.mpr ?_, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · rw [hx, List.length_append]; omega
  · rw [hx, List.getElem?_append_left hn]; exact there
  · rw [hx, List.take_append_of_le_length (Nat.le_of_lt hn)]
    exact keysOk_grows own grown ok

theorem judged_grows {has : Has} {kel kel' : Ident → List Event}
    (grown : ∀ x, ∃ more, kel' x = kel x ++ more) : ∀ (chain : List Action) (g : Group),
    judged version has kel g chain = true → judged version has kel' g chain = true
  | [], _, _ => rfl
  | a :: rest, g, h => by
    unfold judged at h ⊢
    split at h
    · cases h
    · obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr
        ⟨placed_grows _ grown here, judged_grows grown rest _ later⟩

theorem judged_snoc {has : Has} {kel : Ident → List Event} {a : Action} {own : Own} :
    ∀ (chain : List Action) (g : Group) {last : Group},
    judged version has kel g chain = true → follow version has g chain = some last →
    has.rules (metBy version last a) = some own → own.placed kel a = true →
    judged version has kel g (chain ++ [a]) = true
  | [], g, last, _, hf, ho, hp => by
    cases hf; simp [judged, ho, hp]
  | b :: rest, g, last, hj, hf, ho, hp => by
    unfold judged at hj
    split at hj
    · cases hj
    · next own' ho' =>
      obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp hj
      simp only [follow, ho', Option.bind_some] at hf
      simp only [List.cons_append, judged, ho', here, Bool.true_and]
      exact judged_snoc rest _ later hf ho hp

theorem upd_grows (kel : Ident → List Event) (x : Ident) (e : Event) :
    ∀ y, ∃ more, upd kel x (kel x ++ [e]) y = kel y ++ more := by
  intro y
  by_cases here : y = x
  · subst here; exact ⟨[e], upd_same _ _ _⟩
  · exact ⟨[], by rw [upd_other _ _ here, List.append_nil]⟩

/-- **The keys of a copy are judged the same**: whatever a server took, in whatever
    order it came, the histories and the chain alone show its keys and signatures
    right, to a server or a program that has the versions. -/
theorem the_keys_of_a_copy_are_judged_the_same {has : Has} {s : State} (h : Served version has s) :
    (∀ gid, judged version has s.kel Group.none (s.chain gid) = true) ∧
      ∀ x, has.records [] (s.kel x) = true := by
  induction h with
  | empty => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @step s s' op _ done ih =>
    have key : ∀ (also : Option (Option Own)) (x : Ident) (e : Event), (∀ a, e ≠ .ixn a) →
        keyEvent has also s x e = .ok s' →
        (∀ gid, judged version has s'.kel Group.none (s'.chain gid) = true) ∧
          ∀ y, has.records [] (s'.kel y) = true := by
      intro also x e other ht
      obtain ⟨rfl, ok, _⟩ := keyEvent_ok ht
      refine ⟨fun gid => judged_grows (upd_grows s.kel x e) _ _ (ih.1 gid), fun y => ?_⟩
      show has.records [] (upd s.kel x (s.kel x ++ [e]) y) = true
      by_cases here : y = x
      · subst here
        rw [upd_same, records_snoc, ih.2 y, List.nil_append]
        cases e with
        | ixn a => exact absurd rfl (other a)
        | _ => simpa using ok
      · rw [upd_other _ _ here]; exact ih.2 y
    cases op with
    | host e =>
      have done : keyEvent has none s e.pfx (.icp e) = .ok s' := by simpa only [serve] using done
      exact key _ _ _ (by intro a; simp) done
    | rotate r => exact key _ _ _ (by intro a; simp) done
    | admit now a =>
      unfold serve at done
      simp only at done
      split at done
      · cases done
      · split at done
        · cases done
        · next own ho =>
          split at done
          · next ok =>
            cases done
            obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.mp ho
            have grown := upd_grows s.kel a.signer (.ixn a)
            constructor
            · intro gid
              show judged version has (upd s.kel a.signer (s.kel a.signer ++ [.ixn a])) Group.none
                (upd s.chain a.gid (s.chain a.gid ++ [a]) gid) = true
              by_cases here : gid = a.gid
              · subst here
                rw [upd_same]
                refine judged_snoc _ _ (judged_grows grown _ _ (ih.1 _)) hg ho ?_
                refine List.any_eq_true.mpr ⟨(s.kel a.signer).length, ?_, ?_⟩
                · rw [upd_same]; simp
                · rw [upd_same]
                  simpa using keysOk_grows own grown (Bool.and_eq_true_iff.mp ok).1
              · rw [upd_other _ _ here]; exact judged_grows grown _ _ (ih.1 gid)
            · intro y
              show has.records [] (upd s.kel a.signer (s.kel a.signer ++ [.ixn a]) y) = true
              by_cases here : y = a.signer
              · subst here; rw [upd_same, records_snoc, ih.2 _]; rfl
              · rw [upd_other _ _ here]; exact ih.2 y
          · cases done

/-- And a newer server or program judges it so too. -/
theorem judged_by_the_newer {newer older : Has} (h : Extends newer older)
    {kel : Ident → List Event} : ∀ (chain : List Action) (g : Group),
    judged version older kel g chain = true → judged version newer kel g chain = true
  | [], _, _ => rfl
  | a :: rest, g, hj => by
    unfold judged at hj ⊢
    split at hj
    · cases hj
    · next own ho =>
      simp only [h.rules _ _ ho]
      obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp hj
      exact Bool.and_eq_true_iff.mpr ⟨here, judged_by_the_newer h rest _ later⟩

/-! ## Nobody is locked out -/

theorem home_of_snoc {kel : List Event} {e : Event} {gid : GroupId}
    (h : home (kel ++ [e]) = some gid) :
    (kel = [] ∧ ∃ i, e = .icp i) ∨ (kel ≠ [] ∧ home kel = some gid) := by
  cases kel with
  | nil => cases e <;> simp_all [home]
  | cons x xs => cases x <;> simp_all [home]

/-- One version takes every change of key that another takes. -/
def Takes (a b : Own) : Prop := ∀ kel r, a.keyOk kel (.rot r) = true → b.keyOk kel (.rot r) = true

theorem lately_mono {a b : Own} (h : Takes a b) : ∀ (kel before : List Event) (p q : Bool),
    (p = true → q = true) → a.lately before p kel = true → b.lately before q kel = true
  | [], _, _, _, hpq, hl => hpq hl
  | .rot r :: rest, before, p, q, hpq, hl =>
    lately_mono h rest _ _ _ (by
      intro both
      obtain ⟨hp, hk⟩ := Bool.and_eq_true_iff.mp both
      simp [hpq hp, h _ _ hk]) hl
  | .ixn _ :: rest, before, _, _, _, hl => lately_mono h rest _ _ _ id hl
  | .icp _ :: rest, before, _, _, _, hl => lately_mono h rest _ _ _ id hl

/-- What an operation did that a server took. -/
theorem serve_ok {has : Has} {s s' : State} {op : Op} (h : serve version has s op = .ok s') :
    match op with
    | .host e => s' = State.with s e.pfx (.icp e)
    | .rotate r => s' = State.with s r.pfx (.rot r) ∧
        ∃ o, inForce version has (ownChain s r.pfx) = some o ∧
          o.keyOk (s.kel r.pfx) (.rot r) = true
    | .admit _ a => s' = s.append a ∧ (a.payload.isGenesis = true → s.chain a.gid = []) := by
  cases op with
  | host e =>
    have h : keyEvent has none s e.pfx (.icp e) = .ok s' := by simpa only [serve] using h
    exact (keyEvent_ok h).1
  | rotate r =>
    obtain ⟨same, _, also⟩ := keyEvent_ok h
    exact ⟨same, also _ rfl⟩
  | admit now a =>
    unfold serve at h
    simp only at h
    split at h
    · cases h
    · next again =>
      split at h
      · cases h
      · split at h
        · cases h
          refine ⟨rfl, fun hg => ?_⟩
          simpa [hg] using again
        · cases h

/-- What a set of versions, one or more for each chain, takes of the changes of key a
    server has recorded: all of them, when each takes what the version in force takes
    and what those of the chain before took. -/
theorem lately_served {has : Has} (T : List Action → Own → Prop)
    (arrives : ∀ chain own o, T chain own → inForce version has chain = some o → Takes o own)
    (goes : ∀ chain a own, T (chain ++ [a]) own → (a.payload.isGenesis = true → chain = []) →
      ∃ o, T chain o ∧ Takes o own)
    {s : State} (h : Served version has s) :
    ∀ gid own, T (s.chain gid) own → ∀ x, home (s.kel x) = some gid →
      own.lately [] true (s.kel x) = true := by
  induction h with
  | empty => intro _ _ _ x hx; cases hx
  | @step s s' op _ done ih =>
    have done := serve_ok done
    intro gid own ht x hx
    cases op with
    | host e =>
      simp only at done
      subst done
      have ht : T (s.chain gid) own := ht
      by_cases here : x = e.pfx
      · subst here
        simp only [State.with, upd_same] at hx ⊢
        rw [lately_snoc]
      · simp only [State.with, upd_other _ _ here] at hx ⊢
        exact ih gid own ht x hx
    | rotate r =>
      obtain ⟨rfl, o, ho, ok⟩ := done
      have ht : T (s.chain gid) own := ht
      by_cases here : x = r.pfx
      · subst here
        simp only [State.with, upd_same] at hx ⊢
        rcases home_of_snoc hx with ⟨_, i, no⟩ | ⟨_, hh⟩
        · cases no
        · have chain : ownChain s r.pfx = s.chain gid := by simp [ownChain, hh]
          rw [chain] at ho
          rw [lately_snoc]
          simp [ih gid own ht _ hh, arrives _ _ _ ht ho _ _ ok]
      · simp only [State.with, upd_other _ _ here] at hx ⊢
        exact ih gid own ht x hx
    | admit now a =>
      obtain ⟨rfl, genesis⟩ := done
      have before : ∃ o, T (s.chain gid) o ∧ Takes o own := by
        by_cases here : gid = a.gid
        · subst here
          simp only [State.append, upd_same] at ht
          exact goes _ _ _ ht genesis
        · simp only [State.append, upd_other _ _ here] at ht
          exact ⟨own, ht, fun _ _ => id⟩
      obtain ⟨o, hto, mono⟩ := before
      by_cases here : x = a.signer
      · subst here
        simp only [State.append, upd_same] at hx ⊢
        rw [lately_snoc]
      · simp only [State.append, upd_other _ _ here] at hx ⊢
        exact lately_mono mono _ _ _ _ id (ih gid o hto x hx)

theorem follow_snoc {has : Has} {a : Action} : ∀ (chain : List Action) (g : Group) {last : Group},
    follow version has g (chain ++ [a]) = some last → ∃ g' own,
      follow version has g chain = some g' ∧ has.rules (metBy version g' a) = some own ∧
        last = (own.step g' a).group
  | [], g, last, h => by
    obtain ⟨own, ho, hr⟩ := Option.bind_eq_some_iff.mp h
    cases hr
    exact ⟨g, own, rfl, ho, rfl⟩
  | b :: rest, g, last, h => by
    obtain ⟨own, ho, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g', own', hf, ho', hl⟩ := follow_snoc rest _ hr
    exact ⟨g', own', by simp only [follow, ho, Option.bind_some, hf], ho', hl⟩

/-- **Nobody is locked out**: every change of key a server has recorded is taken by the
    version in force in the group, now and after any vote, when each newer version
    takes the changes of key that the older ones take and no version, where it is in
    force, brings an older one. No version has to take what comes after it. -/
theorem nobody_is_locked_out {has : Has}
    (later : ∀ v w a b, has.rules v = some a → has.rules w = some b → v ≤ w → Takes a b)
    (oldest : ∃ v own, has.known.head? = some v ∧ has.rules v = some own ∧
      ∀ w o, has.rules w = some o → v ≤ w)
    (onward : ∀ v own, has.rules v = some own → ∀ g a, version g.config = v →
      a.payload.isGenesis = false → version g.config ≤ version (own.step g a).group.config)
    {s : State} (h : Served version has s) {own : Own} (x : Ident) {gid : GroupId}
    (of_ : home (s.kel x) = some gid)
    (force : inForce version has (s.chain gid) = some own) :
    own.lately [] true (s.kel x) = true := by
  obtain ⟨v₀, first_, hv₀, ho₀, least⟩ := oldest
  have start : inForce version has [] = some first_ := by simp [inForce, hv₀, ho₀]
  refine lately_served (fun chain o => inForce version has chain = some o) ?_ ?_ h gid own
    force x of_
  · intro chain b a ha hb
    rw [ha] at hb
    cases hb
    exact fun _ _ => id
  · intro chain a last hl genesis
    have ne : (chain ++ [a]).isEmpty = false := by simp
    simp only [inForce, ne, Bool.false_eq_true, if_false] at hl
    obtain ⟨g', hg', hlast⟩ := Option.bind_eq_some_iff.mp hl
    cases hc : chain with
    | nil => exact ⟨first_, start, later _ _ _ _ ho₀ hlast (least _ _ hlast)⟩
    | cons b rest =>
      subst hc
      obtain ⟨g, o, hg, ho, rfl⟩ := follow_snoc _ _ hg'
      have no : a.payload.isGenesis = false := by
        cases hp : a.payload.isGenesis with
        | false => rfl
        | true => exact absurd (genesis hp) (by simp)
      rw [metBy_member no] at ho
      refine ⟨o, ?_, later _ _ _ _ ho hlast (onward _ _ ho g a rfl no)⟩
      have hg : groupBy version has (b :: rest) = some g := hg
      simp [inForce, hg, ho]

/-! ## The rules of today are the first version -/

section
variable (C : Assumptions) (skew : Nat) (judge : Judge)

/-- Today's rules, as one version. -/
def first : Own where
  keyOk kel
    | .icp e => kel.isEmpty && C.icpOk e
    | .rot r => C.rotOk kel r && tip C kel == some r.p
    | .ixn _ => false
  signed kel a := C.sigOk a && tip C kel == some a.p
  takes s now a := decide (Admissible C skew judge now s a)
  passes g t := (advance g t).1
  judgedOn := Group.judgedOn
  step g a := g.step (idOf C) skew a

/-- Along a chain that starts from `g`, every action is met by the version `v`. -/
def Stays (version : Config → Nat) (v : Nat) (g : Group) : List Action → Prop
  | [] => True
  | a :: rest => metBy version g a = v ∧ Stays version v (g.step (idOf C) skew a).group rest

variable {C skew judge}

theorem follow_today {has : Has} {v : Nat} (hv : has.rules v = some (first C skew judge)) :
    ∀ (chain : List Action) (g : Group), Stays C skew version v g chain →
      follow version has g chain
        = some (chain.foldl (fun g a => (g.step (idOf C) skew a).group) g)
  | [], _, _ => rfl
  | a :: rest, g, st => by
    simp only [follow, st.1, hv, Option.bind_some, List.foldl_cons]
    exact follow_today hv rest _ st.2

theorem stays_snoc {v : Nat} {a : Action} : ∀ (chain : List Action) (g : Group),
    Stays C skew version v g (chain ++ [a]) → Stays C skew version v g chain ∧
      metBy version (chain.foldl (fun g a => (g.step (idOf C) skew a).group) g) a = v
  | [], _, st => ⟨trivial, st.1⟩
  | b :: rest, g, st =>
    have ih := stays_snoc rest _ st.2
    ⟨⟨st.1, ih.1⟩, ih.2⟩

/-- While a group stays at the first version its group is the one it always was. -/
theorem group_today {has : Has} {v : Nat} (hv : has.rules v = some (first C skew judge))
    {chain : List Action} (st : Stays C skew version v Group.none chain) :
    groupBy version has chain = some (group C skew chain) :=
  follow_today hv chain _ st

/-- What time and actions have left at the first version is still there. -/
theorem stays_now {has : Has} {v : Nat} (hv : has.rules v = some (first C skew judge))
    (oldest : has.known.head? = some v) {chain : List Action}
    (st : Stays C skew version v Group.none chain)
    (still : chain ≠ [] → version (group C skew chain).config = v) :
    inForce version has chain = some (first C skew judge) := by
  unfold inForce
  split
  · simp [oldest, hv]
  · next founded =>
    simp [group_today hv st, still (by intro no; simp [no] at founded), hv]

/-- A chain that stays, and whose next action the first version meets as well. -/
def StaysOn (C : Assumptions) (skew : Nat) (version : Config → Nat) (v : Nat)
    (chain : List Action) : Prop :=
  Stays C skew version v Group.none chain ∧
    (chain ≠ [] → version (group C skew chain).config = v)

/-- The changes of key recorded for a group that stays are right by today's rules, on a
    server that has newer versions too. -/
theorem changes_right_today {has : Has} {v : Nat}
    (hv : has.rules v = some (first C skew judge)) (oldest : has.known.head? = some v)
    {s : State} (h : Served version has s) {gid : GroupId}
    (st : StaysOn C skew version v (s.chain gid)) (x : Ident)
    (of_ : home (s.kel x) = some gid) :
    (first C skew judge).lately [] true (s.kel x) = true := by
  refine lately_served
    (fun chain own => own = first C skew judge ∧ StaysOn C skew version v chain)
    ?_ ?_ h gid _ ⟨rfl, st⟩ x of_
  · rintro chain _ o ⟨rfl, st⟩ ho
    rw [stays_now hv oldest st.1 st.2] at ho
    cases ho
    exact fun _ _ => id
  · rintro chain a _ ⟨rfl, st, _⟩ genesis
    refine ⟨_, ⟨rfl, ?_⟩, fun _ _ => id⟩
    obtain ⟨before, met⟩ := stays_snoc _ _ st
    refine ⟨before, fun founded => ?_⟩
    unfold metBy at met
    split at met
    · next hp => exact absurd (genesis (by simp [hp, Payload.isGenesis])) founded
    · exact met

/-- **While a group stays at the first version nothing is different for it**, on a
    server that has newer versions too. A change of key of anybody made for the group
    is recorded when it was before, and only then. -/
theorem changes_as_today {has : Has} {v : Nat}
    (hv : has.rules v = some (first C skew judge)) (oldest : has.known.head? = some v)
    (s : State) (r : Rotation) (st : StaysOn C skew version v (ownChain s r.pfx)) (s' : State) :
    serve version has s (.rotate r) = .ok s' ↔ rotate C s r = some s' := by
  have force := stays_now hv oldest st.1 st.2
  have some_ : (first C skew judge).keyOk (s.kel r.pfx) (.rot r) = true →
      has.some (·.keyOk (s.kel r.pfx) (.rot r)) = true := fun ok =>
    List.any_eq_true.mpr ⟨v, List.mem_of_mem_head? oldest, by simp [hv, ok]⟩
  constructor
  · intro taken
    obtain ⟨rfl, o, ho, ok⟩ := serve_ok taken
    rw [force] at ho
    cases ho
    have ok : (C.rotOk (s.kel r.pfx) r && tip C (s.kel r.pfx) == some r.p) = true := ok
    simp only [rotate, ok, if_true]; rfl
  · intro done
    unfold rotate at done
    split at done
    · next ok =>
      cases done
      have ok : (first C skew judge).keyOk (s.kel r.pfx) (.rot r) = true := ok
      simp only [serve, keyEvent, some_ ok, if_true, force, ok]; rfl
    · cases done

/-- An action of anybody made for the group is taken when it was, and refused when it
    was. Whoever founds or is added must have a first key that today's server records:
    it would not have here one of a newer kind. -/
theorem actions_as_today {has : Has} {v : Nat}
    (hv : has.rules v = some (first C skew judge)) (oldest : has.known.head? = some v)
    {s : State} (h : Served version has s) (now : Nat) (a : Action)
    (still : StaysOn C skew version v (s.chain a.gid))
    (starts : s.chain a.gid = [] → metBy version Group.none a = v)
    (mine : home (s.kel a.signer) = some a.gid)
    (keys : ∀ x, a.payload = .add x ∨ a.payload.isGenesis = true ∧ x = a.signer →
      (first C skew judge).starts (s.kel x) = true) :
    serve version has s (.admit now a) =
      match admit C skew judge now s a with
      | some s' => .ok s'
      | none => .error .notRight := by
  by_cases again : a.payload.isGenesis && !(s.chain a.gid).isEmpty
  · have no : ¬ Admissible C skew judge now s a := by
      intro ok
      obtain ⟨g, e⟩ := Bool.and_eq_true_iff.mp again
      simp [(ok.2.2.2.1 g).1] at e
    simp [serve, again, admit, no]
  have met : metBy version (group C skew (s.chain a.gid)) a = v := by
    by_cases empty : s.chain a.gid = []
    · rw [empty]; exact starts empty
    · have no : a.payload.isGenesis = false := by
        cases hp : a.payload.isGenesis with
        | false => rfl
        | true => exact absurd (by simp [hp, empty]) again
      unfold metBy
      split
      · next hp => simp [hp, Payload.isGenesis] at no
      · exact still.2 empty
  unfold serve
  simp only [again, Bool.false_eq_true, if_false, group_today hv still.1, Option.bind_some, met,
    hv, admit]
  by_cases ok : Admissible C skew judge now s a
  · have takes : (first C skew judge).takes s now a = true := by simp [first, ok]
    have right : (first C skew judge).keysOk s.kel (s.kel a.signer) a = true := by
      unfold Own.keysOk
      simp only [Bool.and_eq_true]
      refine ⟨⟨by simp [first, ok.1, ok.2.1],
        changes_right_today hv oldest h still _ mine⟩, ?_⟩
      split
      · next hp => exact keys _ (.inr ⟨by simp [hp, Payload.isGenesis], rfl⟩)
      · next x hp => exact keys x (.inl hp)
      · rfl
    simp [right, takes, ok]
  · have takes : (first C skew judge).takes s now a = false := by simp [first, ok]
    simp [takes, ok]

/-- And the inceptions today's server records are recorded, whatever versions there
    are beside. -/
theorem identities_as_today {has : Has} {v : Nat}
    (hv : has.rules v = some (first C skew judge)) (oldest : has.known.head? = some v)
    {s s' : State} {e : Inception} (done : host C s e = some s') :
    serve version has s (.host e) = .ok s' := by
  unfold host at done
  split at done
  · next ok =>
    cases done
    have empty : s.kel e.pfx = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
    have some_ : has.some (·.keyOk (s.kel e.pfx) (.icp e)) = true :=
      List.any_eq_true.mpr ⟨v, List.mem_of_mem_head? oldest, by simpa [hv, first] using ok⟩
    simp only [serve, keyEvent, some_, if_true, State.with]
    simp [empty]
  · cases done

/-- The application's version is read where it always was. -/
theorem app_version_today {has : Has} (g : Group)
    (hv : has.rules (version g.config) = some (first C skew judge)) (a : Action)
    (later : a.payload.isGenesis = false) :
    appVersion version has g a = some (g.judgedOn a).config.rules := by
  unfold appVersion
  split
  · next c k hp => simp [hp, Payload.isGenesis] at later
  · simp [hv, first]

end

/-! ## Another kind of key -/

section
variable {Kind : Type} (S : Scheme Kind) (C : Assumptions)

/-- A version checks a change of key at least as the kinds ask: to the key promised
    before, signed by it, on the latest event. -/
def Checks (own : Own) : Prop :=
  ∀ kel r, own.keyOk kel (.rot r) = true →
    S.eventOk kel (.rot r) = true ∧ tip C kel = some r.p

/-- A version keeps the promises: it takes every such change, whatever the kind. -/
def KeepsPromises (own : Own) : Prop :=
  ∀ kel r, S.eventOk kel (.rot r) = true → tip C kel = some r.p → own.keyOk kel (.rot r) = true

theorem tip_snoc (kel : List Event) (e : Event) : tip C (kel ++ [e]) = some (C.digest e) := by
  simp [tip]

/-- A version that keeps the promises takes the changes of every version that checks
    them: what `nobody_is_locked_out` asks of a newer one. -/
theorem keeping_takes {a b : Own} (checks : Checks S C a) (keeps : KeepsPromises S C b) :
    Takes a b := fun kel r ok => keeps kel r (checks kel r ok).1 (checks kel r ok).2

/-- **A change of key never stops a member** who is not locked out: an action that
    neither founds nor adds is taken for its signature and the group's rules alone. -/
theorem no_change_stops_a_member {has : Has} {own : Own} {s : State} {g : Group}
    (now : Nat) (a : Action)
    (hg : groupBy version has (s.chain a.gid) = some g)
    (force : has.rules (version g.config) = some own)
    (right : own.lately [] true (s.kel a.signer) = true)
    (later : a.payload.isGenesis = false) (adds : ∀ x, a.payload ≠ .add x) :
    serve version has s (.admit now a) =
      if own.signed (s.kel a.signer) a && own.takes s now a then .ok (s.append a)
      else .error .notRight := by
  have met : metBy version g a = version g.config := by
    unfold metBy; split
    · next c k hp => simp [hp, Payload.isGenesis] at later
    · rfl
  have keys : own.keysOk s.kel (s.kel a.signer) a = own.signed (s.kel a.signer) a := by
    unfold Own.keysOk
    rw [right]
    split
    · next hp => simp [hp, Payload.isGenesis] at later
    · next x hp => exact absurd hp (adds x)
    · simp
  simp only [serve, later, Bool.false_and, Bool.false_eq_true, if_false, hg, Option.bind_some,
    met, force, keys]

/-- One change, to the key promised before. -/
theorem one_change {has : Has} {own : Own} {s : State} (keeps : KeepsPromises S C own)
    {v : Nat} (known : v ∈ has.known) (hv : has.rules v = some own) (x : Ident)
    (force : inForce version has (ownChain s x) = some own)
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
    have some_ : has.some (·.keyOk (s.kel x) (.rot ⟨x, p, body⟩)) = true :=
      List.any_eq_true.mpr ⟨v, known, by simp [hv, ok]⟩
    simp only [serve, keyEvent, some_, if_true, force, ok]
  all_goals simp [Scheme.keyOf, Scheme.promiseOf, Scheme.standing, List.foldl_append, read]

/-- **Everybody goes on** in a group whose version in force keeps the promises, whatever
    kind of key it wants: whoever holds the key they promised comes, with two changes,
    to any key they like. No vote and nobody else is needed. By
    `nobody_is_locked_out` and `no_change_stops_a_member` their actions are then taken
    as anybody's. -/
theorem everybody_goes_on {has : Has} {own : Own} {s : State}
    (h : Served version has s) (keeps : KeepsPromises S C own)
    {v : Nat} (known : v ∈ has.known) (hv : has.rules v = some own) (x : Ident)
    (force : inForce version has (ownChain s x) = some own)
    {p : Digest} (tipped : tip C (s.kel x) = some p)
    (k wanted : Key Kind) (promised : S.promiseOf (s.kel x) = some (S.commit k))
    (signs : ∀ m, ∃ sig, S.holds k m sig = true)
    (signs' : ∀ m, ∃ sig, S.holds wanted m sig = true)
    (writable : ∀ v : Reveal Kind, ∃ body, S.reads body = some v) :
    ∃ s', Served version has s' ∧ s'.chain = s.chain ∧ S.keyOf (s'.kel x) = some wanted ∧
      ∃ r₁ r₂, s'.kel x = s.kel x ++ [.rot r₁, .rot r₂] := by
  obtain ⟨r₁, h₁, _, promised₁⟩ := one_change (version := version) S C keeps known hv x
    force tipped k promised (S.commit wanted) signs writable
  have kel₁ : (State.with s x (.rot r₁)).kel x = s.kel x ++ [.rot r₁] := by
    simp [State.with, upd_same]
  have same : ownChain (State.with s x (.rot r₁)) x = ownChain s x := by
    have ne : s.kel x ≠ [] := by intro no; simp [no, tip] at tipped
    unfold ownChain
    rw [kel₁]
    cases hk : s.kel x with
    | nil => exact absurd hk ne
    | cons e es => cases e <;> rfl
  obtain ⟨r₂, h₂, key₂, _⟩ := one_change (version := version) (s := State.with s x (.rot r₁))
    S C keeps known hv x (by rw [same]; exact force)
    (by rw [kel₁]; exact tip_snoc C _ _) wanted (by rw [kel₁]; exact promised₁)
    (S.commit wanted) signs' writable
  refine ⟨_, .step _ (.step _ h h₁) h₂, rfl, ?_, r₁, r₂, ?_⟩
  · simpa [State.with, upd_same, kel₁] using key₂
  · simp [State.with, upd_same]

/-- **Whoever has made a change that the version in force refuses is stuck** while it is
    in force: none of their actions is taken, and no further change of key helps. A
    newer version that takes the change lets them go on. -/
theorem stuck {has : Has} {own : Own} {s : State} {g : Group} (a : Action)
    (hg : groupBy version has (s.chain a.gid) = some g)
    (force : has.rules (version g.config) = some own)
    (later : a.payload.isGenesis = false)
    (refused : own.lately [] true (s.kel a.signer) = false) :
    (∀ now, serve version has s (.admit now a) = .error .notRight) ∧
      ∀ r, own.lately [] true (s.kel a.signer ++ [.rot r]) = false := by
  have met : metBy version g a = version g.config := by
    unfold metBy; split
    · next c k hp => simp [hp, Payload.isGenesis] at later
    · rfl
  refine ⟨fun now => ?_, fun r => ?_⟩
  · simp [serve, later, hg, met, force, Own.keysOk, refused]
  · rw [lately_snoc]; simp [refused]

end

end KelGroups.Sovereign.OwnRules
