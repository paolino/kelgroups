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

/-- How a state is written out, and that nothing of it is lost. -/
structure Layout (κ β σ : Type) where
  out : σ → Disk κ β
  back : Disk κ β → σ
  whole : ∀ s, back (out s) = s

/-- A program that takes actions from the disk, and is right: on the disk of a
    state it refuses what the model refuses, for the same reason, and else the
    disk with its changes is the disk of the state the model comes to. -/
structure Program (L : Layout κ β σ) (step : σ → α → Except ε σ) where
  take : α → Looks κ β (Except ε (Changes κ β))
  right : ∀ s a,
    ((take a).on (L.out s)).map (write (L.out s)) = (step s a).map L.out

variable {L : Layout κ β σ} {step : σ → α → Except ε σ}

/-- One action taken from the disk. -/
def Program.act (p : Program L step) (d : Disk κ β) (a : α) : Except ε (Disk κ β) :=
  ((p.take a).on d).map (write d)

/-- What a device has after actions that came: a refused one stops it there. -/
def actions (f : σ → α → Except ε σ) (s : σ) : List α → Except ε σ
  | [] => .ok s
  | a :: rest => (f s a).bind (actions f · rest)

/-- **The disk is the state.** From the disk of a state, any actions leave the
    disk of the state the model comes to, or are refused as the model refuses. -/
theorem disk_is_the_state (p : Program L step) (as : List α) (s : σ) :
    actions p.act (L.out s) as = (actions step s as).map L.out := by
  induction as generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have h : p.act (L.out s) a = (step s a).map L.out := p.right s a
    simp only [actions, h]
    cases step s a with
    | error e => rfl
    | ok t => exact ih t

/-- What is read back is the model's state itself. -/
theorem read_back (p : Program L step) (as : List α) (s t : σ)
    (h : actions step s as = .ok t) :
    (actions p.act (L.out s) as).map L.back = .ok t := by
  rw [disk_is_the_state, h]; simp [Except.map, L.whole]

/-- What the model refuses is refused for the same reason, and there is nothing
    to write. -/
theorem refused_writes_nothing (p : Program L step) (s : σ) (a : α) (e : ε)
    (h : step s a = .error e) : (p.take a).on (L.out s) = .error e := by
  have r := p.right s a
  rw [h] at r
  cases hx : (p.take a).on (L.out s) with
  | error e' => rw [hx] at r; simpa [Except.map] using r
  | ok cs => rw [hx] at r; simp [Except.map] at r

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

end

end KelGroups.Sovereign.Disk
