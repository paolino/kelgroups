/-
  KelGroups.Sovereign.Disk — what a group has come to is on the disk, and a
  device holds in memory only what an action is about.

  The state is the model's, whole and unchanged. It is written on the disk in
  entries, each with a name. To take an action, a program looks at entries, one
  after the other, and what it looks at next can depend on what it found. Then it
  refuses, or it says which entries change. They are written together: a device
  that stops half way finds the state before the action, or the one after it.

  A program is right when, on the disk of a state, it does the model's step. Then
  after any actions the disk is the state the model comes to
  (`disk_is_the_state`), a refused action leaves the disk as it was
  (`refused_writes_nothing`), and entries nobody looked at change nothing of the
  answer (`only_what_was_looked_at`).
-/
namespace KelGroups.Sovereign.Disk

variable {κ β σ α ε ρ : Type}

/-- The entries on the disk, by name. -/
abbrev Disk (κ β : Type) := κ → Option β

/-- An entry as it is after an action: another value, or gone. -/
abbrev Changes (κ β : Type) := List (κ × Option β)

/-- What a program does with the disk: it looks at an entry and goes on from what
    it found, or it is done. It has no other way to know anything of the state. -/
inductive Looks (κ β ρ : Type) where
  | done (answer : ρ)
  | look (entry : κ) (go : Option β → Looks κ β ρ)

namespace Looks

/-- The answer on this disk. -/
def on (d : Disk κ β) : Looks κ β ρ → ρ
  | done r => r
  | look k go => (go (d k)).on d

/-- The entries it looks at on this disk, in order. -/
def seen (d : Disk κ β) : Looks κ β ρ → List κ
  | done _ => []
  | look k go => k :: (go (d k)).seen d

end Looks

section
variable [DecidableEq κ]

/-- All the changes of one action, written together. -/
def write (d : Disk κ β) (cs : Changes κ β) : Disk κ β :=
  cs.foldl (fun d c k => if k = c.1 then c.2 else d k) d

/-- When a disk holds a state. One state can be written in more than one way, as
    a list whose lines are numbered can be numbered otherwise; but a disk holds
    one state at most, so nothing of it is lost. -/
structure Layout (κ β σ : Type) where
  holds : Disk κ β → σ → Prop
  one : ∀ {d s t}, holds d s → holds d t → s = t

/-- What came of an action on the disk is what came of it in the model: both
    refused, for the same reason, or the disk holds the state after it. -/
def Agree (L : Layout κ β σ) : Except ε (Disk κ β) → Except ε σ → Prop
  | .ok d, .ok s => L.holds d s
  | .error e, .error e' => e = e'
  | _, _ => False

/-- A program that takes actions from the disk, and is right: on a disk that holds
    a state it refuses what the model refuses, for the same reason, and else the
    disk with its changes holds the state the model comes to. -/
structure Program (L : Layout κ β σ) (step : σ → α → Except ε σ) where
  take : α → Looks κ β (Except ε (Changes κ β))
  right : ∀ d s a, L.holds d s → Agree L (((take a).on d).map (write d)) (step s a)

variable {L : Layout κ β σ} {step : σ → α → Except ε σ}

/-- One action taken from the disk. -/
def Program.act (p : Program L step) (d : Disk κ β) (a : α) : Except ε (Disk κ β) :=
  ((p.take a).on d).map (write d)

/-- What a device has after actions that came: a refused one stops it there. -/
def actions (f : σ → α → Except ε σ) (s : σ) : List α → Except ε σ
  | [] => .ok s
  | a :: rest => (f s a).bind (actions f · rest)

/-- **The disk is the state.** From a disk that holds a state, any actions leave a
    disk that holds the state the model comes to, or are refused as the model
    refuses. -/
theorem disk_is_the_state (p : Program L step) (as : List α) (d : Disk κ β) (s : σ)
    (h : L.holds d s) : Agree L (actions p.act d as) (actions step s as) := by
  induction as generalizing d s with
  | nil => exact h
  | cons a rest ih =>
    have r : Agree L (p.act d a) (step s a) := p.right d s a h
    simp only [actions]
    cases hd : p.act d a <;> cases hs : step s a <;> rw [hd, hs] at r
    · exact r
    · exact r.elim
    · exact r.elim
    · exact ih _ _ r

/-- Whatever state is read from the disk afterwards is the model's. -/
theorem read_back (p : Program L step) (as : List α) (d d' : Disk κ β) (s t u : σ)
    (h : L.holds d s) (hd : actions p.act d as = .ok d')
    (hs : actions step s as = .ok t) (hu : L.holds d' u) : u = t := by
  have r := disk_is_the_state p as d s h
  rw [hd, hs] at r
  exact L.one hu r

/-- What the model refuses is refused for the same reason, and there is nothing
    to write. -/
theorem refused_writes_nothing (p : Program L step) (d : Disk κ β) (s : σ) (a : α)
    (e : ε) (hd : L.holds d s) (h : step s a = .error e) :
    (p.take a).on d = .error e := by
  have r := p.right d s a hd
  rw [h] at r
  cases hx : (p.take a).on d with
  | error e' => rw [hx] at r; exact congrArg _ r
  | ok cs => rw [hx] at r; exact r.elim

omit [DecidableEq κ] in
/-- Entries that were not looked at can be anything: the answer is the same. So
    they never have to be in memory. -/
theorem only_what_was_looked_at (l : Looks κ β ρ) (d d' : Disk κ β)
    (h : ∀ k ∈ l.seen d, d k = d' k) : l.on d = l.on d' := by
  induction l with
  | done r => rfl
  | look k go ih =>
    have hk : d k = d' k := h k (by simp [Looks.seen])
    simp only [Looks.on]
    rw [← hk]
    exact ih (d k) fun x hx => h x (by simp [Looks.seen, hx])

/-! ## Two at once

Two tabs of one browser have one disk. While one looks at entries the other may
write, so it can see an entry from before and the next from after. The disk keeps
the head of the group beside the state, and every action changes it for one that
was never there. Who has looked writes only if the head is still the one they
began with; else they begin again on what there is now. That is enough: the head
is the same only if nobody wrote, and then everything they saw was of one state
(`seen_of_one_state`), so what they write is the model's step from the state that
is on the disk (`written_on_what_is_there`). -/

/-- A program run while others write: the entry it looks at first is of the disk
    at the time `n`, the next one of the disk a moment later. With the answer, the
    time when it has it. -/
def Looks.over (at' : Nat → Disk κ β) (n : Nat) : Looks κ β ρ → ρ × Nat
  | .done r => (r, n)
  | .look k go => (go (at' n k)).over at' (n + 1)

omit [DecidableEq κ] in
theorem Looks.over_later (at' : Nat → Disk κ β) (l : Looks κ β ρ) (n : Nat) :
    n ≤ (l.over at' n).2 := by
  induction l generalizing n with
  | done r => exact Nat.le_refl n
  | look k go ih => exact Nat.le_trans (Nat.le_succ n) (ih (at' n k) (n + 1))

/-- What is on the disk as time goes: the versions come one after the other, and
    no two of them have the same head. -/
structure Shared (κ β η : Type) where
  version : Nat → Nat
  onward : ∀ {m n}, m ≤ n → version m ≤ version n
  disk : Nat → Disk κ β
  head : Nat → η
  never_again : ∀ {v w}, head v = head w → v = w

omit [DecidableEq κ] in
/-- **What was seen is of one state** when the head is still the same: nobody can
    have written in between. -/
theorem seen_of_one_state {η : Type} (t : Shared κ β η) (l : Looks κ β ρ) (n : Nat)
    (same : t.head (t.version (l.over (fun i => t.disk (t.version i)) n).2) =
      t.head (t.version n)) :
    (l.over (fun i => t.disk (t.version i)) n).1 = l.on (t.disk (t.version n)) := by
  have still := t.never_again same
  clear same
  induction l generalizing n with
  | done r => rfl
  | look k go ih =>
    simp only [Looks.over, Looks.on] at still ⊢
    have later := Looks.over_later (fun i => t.disk (t.version i))
      (go (t.disk (t.version n) k)) (n + 1)
    have up := t.onward (Nat.le_succ n)
    have last := t.onward later
    have next : t.version (n + 1) = t.version n :=
      Nat.le_antisymm (still ▸ last) up
    have := ih (t.disk (t.version n) k) (n + 1) (by rw [still, next])
    rw [this, next]

/-- **What is written goes on from what is there**: who looked, and finds the head
    they began with, writes the model's step from the state now on the disk, or
    refuses it as the model does. -/
theorem written_on_what_is_there {η : Type} (p : Program L step) (t : Shared κ β η)
    (a : α) (n : Nat) (s : σ)
    (there : L.holds
      (t.disk (t.version ((p.take a).over (fun i => t.disk (t.version i)) n).2)) s)
    (same : t.head (t.version ((p.take a).over (fun i => t.disk (t.version i)) n).2) =
      t.head (t.version n)) :
    Agree L ((((p.take a).over (fun i => t.disk (t.version i)) n).1).map
        (write (t.disk (t.version ((p.take a).over (fun i => t.disk (t.version i)) n).2))))
      (step s a) := by
  rw [seen_of_one_state t (p.take a) n same, ← t.never_again same]
  exact p.right _ s a there

end

end KelGroups.Sovereign.Disk
