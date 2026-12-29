/-
  KelGroups.Sovereign.OwnRules — the group's own rules by version.

  An application's rules have a version in the settings of the group, and only
  the members' programs need them. The group's own rules — who is a member, what
  the admins decide, the waits, which signatures are good, what is locked — are
  applied by the server too. They have had one version so far. This file says
  what more than one would be; nothing here is in the programs yet.

  An action is met by the version the group had as its last action left it, and
  that version also says what the time in between brings. It cannot be otherwise:
  what time brings is itself among these rules, so newer ones cannot say of
  themselves when they begin. An adoption that comes into force with the waiting
  time is therefore seen by the next action, which the older rules still meet, and
  the newer rules meet the one after. (The application's rules differ: they are
  taken after the time has passed, because time is not among them.)

  Whoever has not the version in force can neither take an action nor show the
  group: a server that has not the newer rules stops recording there, as an older
  program stops reading there. So the admins need the server's word, and the
  members', before they vote; the group can always go to another server.
-/
import KelGroups.Sovereign.Effects

namespace KelGroups.Sovereign.OwnRules

open KERI.Crypto

variable {G : Type}

/-- One version of the group's own rules: which actions are taken, signature
    included, and what the group is after one, with the time that has passed. -/
structure Own (G : Type) where
  takes : G → Action → Bool
  step : G → Action → G

/-- The versions a server or a program has. -/
abbrev Has (G : Type) := Nat → Option (Own G)

variable (version : G → Nat)

/-- One action more: none when it is refused, and when the version in force is
    not among those one has. -/
def take (has : Has G) (g : G) (a : Action) : Option G :=
  (has (version g)).bind fun own => if own.takes g a then some (own.step g a) else none

/-- The group after a history, oldest action first. -/
def follow (has : Has G) (g : G) : List Action → Option G
  | [] => some g
  | a :: rest => (take version has g a).bind fun next => follow has next rest

/-- The newer has every version of the older, unchanged. -/
def Extends (newer older : Has G) : Prop :=
  ∀ v own, older v = some own → newer v = some own

/-- Two have the same rules for every version that both have. -/
def Agree (a b : Has G) : Prop :=
  ∀ v own own', a v = some own → b v = some own' → own = own'

variable {version}

/-- **Who has not the version in force takes nothing**, the server included. -/
theorem without_the_version_nothing_is_taken {has : Has G} {g : G}
    (h : has (version g) = none) (a : Action) : take version has g a = none := by
  simp [take, h]

theorem older_take_is_the_same {newer older : Has G} (h : Extends newer older) {g g' : G}
    {a : Action} (ht : take version older g a = some g') :
    take version newer g a = some g' := by
  obtain ⟨own, hown, ht⟩ := Option.bind_eq_some_iff.mp ht
  simp only [take, h _ _ hown, Option.bind_some, ht]

/-- **The past does not move**: what the older one makes of a history, the newer
    one makes of it too. -/
theorem past_does_not_move {newer older : Has G} (h : Extends newer older) :
    ∀ (history : List Action) (g : G) {last : G},
      follow version older g history = some last →
      follow version newer g history = some last
  | [], _, _, hf => hf
  | a :: rest, g, last, hf => by
    obtain ⟨next, ht, hr⟩ := Option.bind_eq_some_iff.mp hf
    simp only [follow, older_take_is_the_same h ht, Option.bind_some]
    exact past_does_not_move h rest next hr

/-- **One history, one group**: a server and a program, or two programs, that both
    get to the end have the same group. -/
theorem same_group {a b : Has G} (h : Agree a b) :
    ∀ (history : List Action) (g : G) {x y : G},
      follow version a g history = some x → follow version b g history = some y → x = y
  | [], _, x, y, hx, hy => by cases hx; cases hy; rfl
  | act :: rest, g, x, y, hx, hy => by
    obtain ⟨n, hn, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨m, hm, hy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨own, ho, hn⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨own', ho', hm⟩ := Option.bind_eq_some_iff.mp hm
    cases h _ _ _ ho ho'
    split at hn
    · next ht =>
      simp only [ht, if_true] at hm
      cases hn; cases hm
      exact same_group h rest _ hx hy
    · cases hn

/-- What holds of a group through every version, when each version keeps it. -/
theorem kept_through_every_version {has : Has G} {P : G → Prop}
    (keeps : ∀ v own, has v = some own → ∀ g a, own.takes g a = true → P g → P (own.step g a)) :
    ∀ (history : List Action) (g : G) {last : G},
      follow version has g history = some last → P g → P last
  | [], _, _, hf, p => by cases hf; exact p
  | a :: rest, g, last, hf, p => by
    obtain ⟨next, ht, hr⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨own, ho, ht⟩ := Option.bind_eq_some_iff.mp ht
    split at ht
    · next hk =>
      cases ht
      exact kept_through_every_version keeps rest _ hr (keeps _ own ho g a hk p)
    · cases ht

/-- **The version never goes back**, when no version's step brings an older one. -/
theorem never_back {has : Has G}
    (onward : ∀ v own, has v = some own → ∀ g a, own.takes g a = true →
      version g ≤ version (own.step g a))
    (history : List Action) (g : G) {last : G}
    (h : follow version has g history = some last) : version g ≤ version last :=
  kept_through_every_version (P := fun x => version g ≤ version x)
    (fun v own ho x a ht hx => Nat.le_trans hx (onward v own ho x a ht)) history g h
    (Nat.le_refl _)

/-! ## The rules of today are the first version -/

/-- Today's rules as one version, `admits` being what the server checks of an
    action on the group as it stands. -/
def first (idOf : Action → Digest) (skew : Nat) (admits : Group → Action → Bool) :
    Own Group where
  takes := admits
  step g a := (g.step idOf skew a).group

/-- **With today's rules alone nothing is different**: the group followed is the
    replayed one, of every history the server took. -/
theorem today_is_the_first_version (idOf : Action → Digest) (skew : Nat)
    (admits : Group → Action → Bool) (has : Has Group)
    (only : ∀ v own, has v = some own → own = first idOf skew admits) :
    ∀ (history : List Action) (g : Group) {last : Group} (version : Group → Nat),
      follow version has g history = some last →
      last = history.foldl (fun g a => (g.step idOf skew a).group) g
  | [], _, _, _, h => by cases h; rfl
  | a :: rest, g, last, version, h => by
    obtain ⟨next, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨own, ho, ht⟩ := Option.bind_eq_some_iff.mp ht
    cases only _ _ ho
    split at ht
    · cases ht
      exact today_is_the_first_version idOf skew admits has only rest _ version hr
    · cases ht

/-! ## A group that takes another kind of signature

  The group is its version and how many actions it has. The first version takes
  signatures below 100, the second only those from 100 on; an action with the time
  50 is the adoption. -/

namespace Example

structure Small where
  version : Nat
  taken : Nat
  deriving DecidableEq, Repr

def one : Own Small :=
  ⟨fun _ a => a.sig < 100, fun g a => ⟨if a.time = 50 then 2 else g.version, g.taken + 1⟩⟩
def two : Own Small := ⟨fun _ a => 100 ≤ a.sig, fun g _ => ⟨g.version, g.taken + 1⟩⟩

def older : Has Small := fun v => if v = 1 then some one else none
def newer : Has Small := fun v => if v = 1 then some one else if v = 2 then some two else none

def signed (time sig : Nat) : Action :=
  { signer := 1, gid := 1, p := 0, payload := .present, prev := none, time, sig }

def run (has : Has Small) (l : List Action) : Option Small :=
  follow Small.version has ⟨1, 0⟩ l

-- The adoption itself is signed the old way, and what follows the new way.
#guard run newer [signed 1 7, signed 50 7, signed 60 107] == some ⟨2, 3⟩
#guard run newer [signed 1 7, signed 50 107] == none
#guard run newer [signed 1 7, signed 50 7, signed 60 7] == none
-- Before it the older server and the newer one have the same group, and after it
-- the older one takes nothing, however it is signed.
#guard run older [signed 1 7, signed 50 7] == run newer [signed 1 7, signed 50 7]
#guard run older [signed 1 7, signed 50 7, signed 60 7] == none
#guard run older [signed 1 7, signed 50 7, signed 60 107] == none

end Example

end KelGroups.Sovereign.OwnRules
