/-
  KelGroups.Sovereign.Reading — what the members' programs make of what is
  written in a group, now that the server cannot judge it.

  An action that breaks the application's rules is in the history and counts for
  nothing. The same for one whose signer saw another state than the reader: were
  it a reason to stop, whoever writes a false fingerprint would stop everybody.
-/
import KelGroups.Sovereign.Locked

namespace KelGroups.Sovereign.Reading

open KelGroups.Sovereign.Locked

/-- What is locked in an action: something for the application, and the
    fingerprint of its state, before the action, as the signer saw it. -/
structure Body (α : Type) where
  what : α
  seen : Nat

/-- One version of the application's rules. `public` is for what everybody sees,
    members who come and go and time, and never refuses. -/
structure Rules (σ π α : Type) where
  start : σ
  «public» : σ → π → σ
  judge : σ → α → Option σ

/-- A recorded action, as an application meets it. -/
structure Act (π : Type) where
  «public» : π
  /-- The version of the rules in force at this point of the history: a vote of
      the admins, in clear. -/
  version : Nat
  /-- What the action has locked, if anything, by the key in force. -/
  body : Option Nat

/-- What a program shows of an action. -/
inductive Shown where
  /-- It has nothing for the application. -/
  | plain
  | counted
  /-- Recorded, and not counted. -/
  | notValid
  deriving DecidableEq, Repr

section
variable {σ π α : Type}

/-- A program: the versions of the rules it has. -/
abbrev Program (σ π α : Type) := Nat → Option (Rules σ π α)

variable (openBody : Key → Nat → Option (Body α)) (print : σ → Nat)

/-- What the locked part does to the state. -/
def content (r : Rules σ π α) (s : σ) (key : Option Key) : Option Nat → σ × Shown
  | none => (s, .plain)
  | some box =>
    match (key.bind (openBody · box)).bind fun b =>
        if b.seen = print s then r.judge s b.what else none with
    | some s' => (s', .counted)
    | none => (s, .notValid)

/-- One action more: none when the program has not the version in force. The key
    is the one in force at the action. -/
def next (p : Program σ π α) (s : σ) (x : Option Key × Act π) : Option (σ × Shown) :=
  (p x.2.version).map fun r =>
    let c := content openBody print r s x.1 x.2.body
    (r.public c.1 x.2.public, c.2)

/-- The state after a history, oldest action first, from a first state. -/
def read (p : Program σ π α) (s : σ) : List (Option Key × Act π) → Option σ
  | [] => some s
  | x :: xs => (next openBody print p s x).bind fun y => read p y.1 xs

/-- Two programs have the same rules for every version that both have. -/
def Agree (p q : Program σ π α) : Prop :=
  ∀ v r r', p v = some r → q v = some r' → r = r'

/-- Two programs that get to the end of a history have the same state: one that
    is too old says so, and shows no other. -/
theorem same_state {p q : Program σ π α} (h : Agree p q) :
    ∀ (hist : List (Option Key × Act π)) (s : σ) {a b : σ},
      read openBody print p s hist = some a → read openBody print q s hist = some b → a = b := by
  intro hist
  induction hist with
  | nil => intro s a b ha hb; cases ha; cases hb; rfl
  | cons x xs ih =>
    intro s a b ha hb
    obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨z, hz, hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hz
    cases h _ _ _ hr hr'
    exact ih _ ha hb

/-- Nothing that anybody writes stops a program that has the versions in force. -/
theorem nobody_stops_it {p : Program σ π α} :
    ∀ (hist : List (Option Key × Act π)) (s : σ), (∀ x ∈ hist, (p x.2.version).isSome) →
      (read openBody print p s hist).isSome := by
  intro hist
  induction hist with
  | nil => intro s _; rfl
  | cons x xs ih =>
    intro s h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (h x (List.mem_cons_self ..))
    simp only [read, next, hr, Option.map_some, Option.bind_some]
    exact ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- What is not valid changes nothing: what everybody sees of the action does
    what it would do with nothing locked in it. -/
theorem not_valid_counts_nothing {p : Program σ π α} {s : σ} {k : Option Key} {a : Act π}
    {s' : σ} (h : next openBody print p s (k, a) = some (s', .notValid)) :
    next openBody print p s (k, { a with body := none }) = some (s', .plain) := by
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
  simp only [next, hr, Option.map_some]
  simp only at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  rw [← h1]
  cases hb : a.body with
  | none => rfl
  | some box =>
    rw [hb] at h2
    simp only [content] at h2 ⊢
    split at h2
    · cases h2
    · rfl

/-- What counts was judged on the state its signer saw, up to the fingerprint. -/
theorem counted_was_right {p : Program σ π α} {s s' : σ} {k : Option Key} {a : Act π}
    (h : next openBody print p s (k, a) = some (s', .counted)) :
    ∃ r key box b t, p a.version = some r ∧ k = some key ∧ a.body = some box ∧
      openBody key box = some b ∧ b.seen = print s ∧ r.judge s b.what = some t ∧
      s' = r.public t a.public := by
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  cases hb : a.body with
  | none => simp only [hb, content] at h2; cases h2
  | some box =>
    simp only [hb, content] at h1 h2
    split at h2
    · rename_i t ht
      rw [ht] at h1
      obtain ⟨b, ho, hj⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨key, hk, ho⟩ := Option.bind_eq_some_iff.mp ho
      split at hj
      · rename_i hseen
        exact ⟨r, key, box, b, t, hr, hk, rfl, ho, hseen, hj, h1.symm⟩
      · cases hj
    · cases h2

end

/-! ## Carla pledges more than she has -/

/-- A purse: what is put in, and what is taken when there is enough. -/
def purse : Rules Nat Nat Nat := ⟨0, fun s d => s + d, fun s x => if x ≤ s then some (s - x) else none⟩
def bodyOf (key box : Nat) : Option (Body Nat) :=
  (unlock key box).bind fun n => some ⟨n / 100, n % 100⟩
def program : Program Nat Nat Nat := fun v => if v = 1 then some purse else none
def writes (key what seen : Nat) : Option Key × Act Nat := (some key, ⟨0, 1, some (pair key (what * 100 + seen))⟩)
def after (h : List (Option Key × Act Nat)) : Option Nat := read bodyOf id program 20 h
def shown (s : Nat) (x : Option Key × Act Nat) : Option Shown := (next bodyOf id program s x).map Prod.snd

#guard after [writes 5 5 20] == some 15 && shown 20 (writes 5 5 20) == some .counted
-- More than there is, a false fingerprint, or another key: not valid, and the
-- next goes on.
#guard after [writes 5 50 20, writes 5 5 20] == some 15 && shown 20 (writes 5 50 20) == some .notValid
#guard after [writes 5 5 19, writes 5 5 20] == some 15 && shown 20 (writes 5 5 19) == some .notValid
#guard after [(some 6, (writes 5 5 20).2), writes 5 5 20] == some 15
-- Rules this program does not know: no state at all rather than another one.
#guard after [writes 5 5 20, (some 5, { (writes 5 5 15).2 with version := 2 })] == none

end KelGroups.Sovereign.Reading
