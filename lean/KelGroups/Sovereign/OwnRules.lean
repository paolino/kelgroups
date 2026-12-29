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
    version that meets the next action of whoever made it. Until then a server
    records what some version it has takes. The verdict is the same on every copy
    (`a_copy_is_judged_the_same`).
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
  known : List Nat

/-- Some version one has says so. -/
def Has.some (has : Has) (p : Own → Bool) : Bool :=
  has.known.any fun v => (has.rules v).any p

/-- Why something is not taken. A person is told to get a newer program in the first
    case, that no rules known here take it in the second, and in the third that it
    is false. -/
inductive Stop where
  /-- The version in force is not among those one has. -/
  | newer
  /-- No version one has takes this key: a newer one may. -/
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

/-- An inception or a change of key of `x`: recorded when some version takes it,
    whatever the group is at. -/
def keyEvent (has : Has) (s : State) (x : Ident) (e : Event) : Except Stop State :=
  if has.some (·.keyOk (s.kel x) e) then .ok (State.with s x e) else .error .unknown

/-- One operation of a server that has these versions. -/
def serve (has : Has) (s : State) : Op → Except Stop State
  | .host e => keyEvent has s e.pfx (.icp e)
  | .rotate r => keyEvent has s r.pfx (.rot r)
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
  have key : ∀ (x : Ident) (e : Event),
      keyEvent older s x e = .ok s' → keyEvent newer s x e = .ok s' := by
    intro x e ht
    unfold keyEvent at ht ⊢
    split at ht
    · next ok => rw [if_pos (some_extends h ok)]; exact ht
    · cases ht
  cases op with
  | host e => exact key _ _ taken
  | rotate r => exact key _ _ taken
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

/-- **A copy is judged the same**: whatever a server took, in whatever order it came,
    the histories and the chain alone show it right, to a server or a program that
    has the versions. So another server can always take the copy. -/
theorem a_copy_is_judged_the_same {has : Has} {s : State} (h : Served version has s) :
    (∀ gid, judged version has s.kel Group.none (s.chain gid) = true) ∧
      ∀ x, has.records [] (s.kel x) = true := by
  induction h with
  | empty => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | @step s s' op _ done ih =>
    have key : ∀ (x : Ident) (e : Event), (∀ a, e ≠ .ixn a) → keyEvent has s x e = .ok s' →
        (∀ gid, judged version has s'.kel Group.none (s'.chain gid) = true) ∧
          ∀ y, has.records [] (s'.kel y) = true := by
      intro x e other ht
      unfold keyEvent at ht
      split at ht
      · next ok =>
        cases ht
        refine ⟨fun gid => judged_grows (upd_grows s.kel x e) _ _ (ih.1 gid), fun y => ?_⟩
        show has.records [] (upd s.kel x (s.kel x ++ [e]) y) = true
        by_cases here : y = x
        · subst here
          rw [upd_same, records_snoc, ih.2 y, List.nil_append]
          cases e with
          | ixn a => exact absurd rfl (other a)
          | _ => simpa using ok
        · rw [upd_other _ _ here]; exact ih.2 y
      · cases ht
    cases op with
    | host e => exact key _ _ (by intro a; simp) done
    | rotate r => exact key _ _ (by intro a; simp) done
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

/-- Every history a server of today has is right by today's rules. -/
theorem right_today {s : State} (h : Reachable C skew judge s) (x : Ident) :
    (first C skew judge).lately [] true (s.kel x) = true ∧
      (s.kel x ≠ [] → (first C skew judge).starts (s.kel x) = true) := by
  induction h with
  | refl => exact ⟨rfl, fun no => absurd rfl no⟩
  | @tail t op _ ih =>
    have grown : ∀ (i : Ident) (e : Event), (∀ d, e ≠ .icp d) → t.kel i ≠ [] →
        (∀ r, e = .rot r → (first C skew judge).keyOk (t.kel i) (.rot r) = true) →
        (first C skew judge).lately [] true (upd t.kel i (t.kel i ++ [e]) x) = true ∧
          (upd t.kel i (t.kel i ++ [e]) x ≠ [] →
            (first C skew judge).starts (upd t.kel i (t.kel i ++ [e]) x) = true) := by
      intro i e _ there ok
      by_cases here : x = i
      · subst here
        rw [upd_same, lately_snoc]
        refine ⟨?_, fun _ => starts_append _ _ (ih.2 there)⟩
        cases e with
        | rot r => simp only [ih.1, List.nil_append, ok r rfl, Bool.and_self]
        | _ => rfl
      · rw [upd_other _ _ here]; exact ih
    have there : ∀ {i : Ident} {p : Digest}, tip C (t.kel i) = some p → t.kel i ≠ [] := by
      intro i p ht no; simp [no, tip] at ht
    cases op with
    | host e =>
      simp only [step, host]
      split
      · next ok =>
        simp only [Option.getD_some]
        by_cases here : x = e.pfx
        · subst here
          rw [upd_same]
          exact ⟨rfl, fun _ => by simpa [first, Own.starts] using (Bool.and_eq_true_iff.mp ok).2⟩
        · rw [upd_other _ _ here]; exact ih
      · exact ih
    | rotate r =>
      simp only [step, rotate]
      split
      · next ok =>
        have tipped := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
        exact grown r.pfx (.rot r) (by simp) (there tipped)
          (by intro r' same; cases same; simpa [first] using ok)
      · exact ih
    | admit now a =>
      simp only [step, admit]
      split
      · next ok => exact grown a.signer (.ixn a) (by simp) (there ok.2.1) (by simp)
      · exact ih

/-- What a server of today takes has the keys it should, by today's rules. -/
theorem keys_today {s : State} (h : Reachable C skew judge s) {now : Nat} {a : Action}
    (ok : Admissible C skew judge now s a) :
    (first C skew judge).keysOk s.kel (s.kel a.signer) a = true := by
  have there : s.kel a.signer ≠ [] := by
    intro no; have := ok.2.1; simp [no, tip] at this
  unfold Own.keysOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨by simp [first, ok.1, ok.2.1], (right_today h _).1⟩, ?_⟩
  split
  · exact (right_today h _).2 there
  · next x hp =>
    refine (right_today h x).2 fun no => ?_
    have := ok.2.2.2.2
    simp [groupOk, membershipOk, hp, madeFor, no, home] at this
  · rfl

/-- **While a group stays at the first version nothing is different for it**, on a
    server that has newer versions too: an action is taken when it was, and refused
    when it was. -/
theorem actions_as_today {has : Has} {v : Nat}
    (hv : has.rules v = some (first C skew judge)) {s : State}
    (h : Reachable C skew judge s) (now : Nat) (a : Action)
    (st : Stays C skew version v Group.none (s.chain a.gid ++ [a])) :
    serve version has s (.admit now a) =
      match admit C skew judge now s a with
      | some s' => .ok s'
      | none => .error .notRight := by
  obtain ⟨before, met⟩ := stays_snoc _ _ st
  have met : metBy version (group C skew (s.chain a.gid)) a = v := met
  unfold serve
  simp only [group_today hv before, Option.bind_some, met, hv, admit]
  by_cases ok : Admissible C skew judge now s a
  · have fresh : (a.payload.isGenesis && !(s.chain a.gid).isEmpty) = false := by
      cases hp : a.payload.isGenesis with
      | false => rfl
      | true => simp [(ok.2.2.2.1 hp).1]
    have takes : (first C skew judge).takes s now a = true := by simp [first, ok]
    simp [fresh, keys_today h ok, takes, ok]
  · have takes : (first C skew judge).takes s now a = false := by simp [first, ok]
    simp [takes, ok]

/-- **And a server that has only the first version** records the identities and the
    changes of key it recorded, and no other. -/
theorem keys_as_today {has : Has} (only : ∀ v own, has.rules v = some own →
      own = first C skew judge) (some_ : ∃ v ∈ has.known, (has.rules v).isSome) (s : State) :
    (∀ e, serve version has s (.host e) =
      match host C s e with
      | some s' => .ok s'
      | none => .error .unknown) ∧
    ∀ r, serve version has s (.rotate r) =
      match rotate C s r with
      | some s' => .ok s'
      | none => .error .unknown := by
  have any : ∀ p : Own → Bool, has.some p = p (first C skew judge) := by
    intro p
    obtain ⟨v, hv, hs⟩ := some_
    obtain ⟨own, ho⟩ := Option.isSome_iff_exists.mp hs
    cases hp : p (first C skew judge) with
    | true =>
      refine List.any_eq_true.mpr ⟨v, hv, ?_⟩
      rw [ho, only v own ho]; simpa using hp
    | false =>
      refine Bool.eq_false_iff.mpr fun yes => ?_
      obtain ⟨w, _, hw⟩ := List.any_eq_true.mp yes
      cases hr : has.rules w with
      | none => simp [hr] at hw
      | some own' => rw [hr, only w own' hr] at hw; simp [hp] at hw
  constructor
  · intro e
    simp only [serve, keyEvent, any, host, first]
    split
    · next ok =>
      have empty : s.kel e.pfx = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
      simp [State.with, empty]
    · rfl
  · intro r
    simp only [serve, keyEvent, any, rotate, first]
    split <;> rfl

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

/-- Whatever any version has recorded, one that keeps the promises takes. -/
theorem recorded_is_taken {has : Has} {own : Own}
    (checks : ∀ v o, has.rules v = some o → Checks S C o) (keeps : KeepsPromises S C own) :
    ∀ (kel before : List Event), has.records before kel = true →
      own.lately before true kel = true
  | [], _, _ => rfl
  | .ixn a :: rest, before, h => recorded_is_taken checks keeps rest _ h
  | .icp e :: rest, before, h =>
    recorded_is_taken checks keeps rest _ (Bool.and_eq_true_iff.mp h).2
  | .rot r :: rest, before, h => by
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨v, _, hv⟩ := List.any_eq_true.mp here
    cases ho : has.rules v with
    | none => simp [ho] at hv
    | some o =>
      obtain ⟨ok, tipped⟩ := checks v o ho before r (by simpa [ho] using hv)
      simp only [Own.lately, keeps before r ok tipped, Bool.and_true]
      exact recorded_is_taken checks keeps rest _ later

/-- **A change of key never stops a member** in a group whose version keeps the
    promises, whichever version was in force when they made it: an action that
    neither founds nor adds is taken for its signature and the group's rules alone. -/
theorem no_change_stops_a_member {has : Has} {own : Own} {s : State} {g : Group}
    (h : Served version has s) (checks : ∀ v o, has.rules v = some o → Checks S C o)
    (keeps : KeepsPromises S C own) (now : Nat) (a : Action)
    (hg : groupBy version has (s.chain a.gid) = some g)
    (force : has.rules (version g.config) = some own)
    (later : a.payload.isGenesis = false) (adds : ∀ x, a.payload ≠ .add x) :
    serve version has s (.admit now a) =
      if own.signed (s.kel a.signer) a && own.takes s now a then .ok (s.append a)
      else .error .notRight := by
  have met : metBy version g a = version g.config := by
    unfold metBy; split
    · next c k hp => simp [hp, Payload.isGenesis] at later
    · rfl
  have right := recorded_is_taken S C checks keeps _ _ ((a_copy_is_judged_the_same h).2 a.signer)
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
  · have ok : has.some (·.keyOk (s.kel x) (.rot ⟨x, p, body⟩)) = true :=
      List.any_eq_true.mpr ⟨v, known, by simp [hv, keeps _ _ right tipped]⟩
    simp only [serve, keyEvent, ok, if_true]
  all_goals simp [Scheme.keyOf, Scheme.promiseOf, Scheme.standing, List.foldl_append, read]

/-- **Everybody goes on** when the version keeps the promises, whatever kind of key it
    wants in force: whoever holds the key they promised comes, with two changes, to
    any key they like. No vote and nobody else is needed, and by
    `no_change_stops_a_member` their actions are then taken as anybody's. -/
theorem everybody_goes_on {has : Has} {own : Own} {s : State}
    (h : Served version has s) (keeps : KeepsPromises S C own)
    {v : Nat} (known : v ∈ has.known) (hv : has.rules v = some own) (x : Ident)
    {p : Digest} (tipped : tip C (s.kel x) = some p)
    (k wanted : Key Kind) (promised : S.promiseOf (s.kel x) = some (S.commit k))
    (signs : ∀ m, ∃ sig, S.holds k m sig = true)
    (signs' : ∀ m, ∃ sig, S.holds wanted m sig = true)
    (writable : ∀ v : Reveal Kind, ∃ body, S.reads body = some v) :
    ∃ s', Served version has s' ∧ s'.chain = s.chain ∧ S.keyOf (s'.kel x) = some wanted ∧
      ∃ r₁ r₂, s'.kel x = s.kel x ++ [.rot r₁, .rot r₂] := by
  obtain ⟨r₁, h₁, _, promised₁⟩ := one_change (version := version) S C keeps known hv x
    tipped k promised (S.commit wanted) signs writable
  have kel₁ : (State.with s x (.rot r₁)).kel x = s.kel x ++ [.rot r₁] := by
    simp [State.with, upd_same]
  obtain ⟨r₂, h₂, key₂, _⟩ := one_change (version := version) (s := State.with s x (.rot r₁))
    S C keeps known hv x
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
