/-
  KelGroups.Sovereign.CheckpointKeys — the members' side of a checkpoint: the
  key of the group, and what the application has come to.

  At a checkpoint the members keep how many actions there were, the key in force
  with its place, and the state. With these they come to the same keys for all
  that is written later (`keys_go_on`) and to the same state (`reads_on`). The
  keys before are not needed: they open only what was written before.

  Whoever is let in later goes back from link to link as ever, and the last link
  brings them the key of the checkpoint, which opens it (`newcomer_opens_it`).
-/
import KelGroups.Sovereign.Reading
import KelGroups.Sovereign.Keeping

namespace KelGroups.Sovereign.Locked

section
variable (L : Locks)

/-- The keys since a checkpoint, the newest first, and last the one it has: from
    how many actions there were, the key in force there and what came later. -/
def trailFrom (n : Nat) (kept : Option Held) (as : Nat → Holder) : List Entry → List Held
  | [] => kept.toList
  | e :: past =>
    match e.change.bind fun c =>
        accepts L (trailFrom n kept as past).head? e.holders c (as (n + past.length)) with
    | some k => (n + past.length, k) :: trailFrom n kept as past
    | none => trailFrom n kept as past

/-- A key once there does not go. -/
theorem trailFrom_some (n : Nat) (y : Held) (as : Nat → Holder) :
    ∀ since : List Entry, trailFrom L n (some y) as since ≠ [] := by
  intro since
  induction since with
  | nil => simp [trailFrom]
  | cons z l ih => simp only [trailFrom]; split <;> simp [ih]

/-- The members' keys after a checkpoint are those they would have with the whole
    history, without the ones before the checkpoint's. -/
theorem keys_go_on (as : Nat → Holder) (early : List Entry) : ∀ since : List Entry,
    trail L as (since ++ early) =
      trailFrom L early.length (trail L as early).head? as since ++ (trail L as early).tail := by
  intro since
  induction since with
  | nil => cases h : trail L as early <;> simp [trailFrom, h]
  | cons e past ih =>
    have hd : (trail L as (past ++ early)).head? =
        (trailFrom L early.length (trail L as early).head? as past).head? := by
      rw [ih]
      cases h : trailFrom L early.length (trail L as early).head? as past with
      | cons x xs => rfl
      | nil =>
        cases ht : trail L as early with
        | nil => rfl
        | cons y ys =>
          rw [ht] at h; exact absurd h (trailFrom_some L _ y as past)
    simp only [List.cons_append, trail, trailFrom, hd, List.length_append]
    rw [Nat.add_comm past.length early.length]
    split <;> rename_i h <;> simp only [h, ih, List.cons_append]

/-- The key in force is the same. -/
theorem same_key_in_force (as : Nat → Holder) (since early : List Entry) :
    trail L as early ≠ [] →
    (trail L as (since ++ early)).head? =
      (trailFrom L early.length (trail L as early).head? as since).head? := by
  intro hne
  rw [keys_go_on]
  cases h : trailFrom L early.length (trail L as early).head? as since with
  | cons x xs => rfl
  | nil =>
    obtain ⟨y, ys, ht⟩ := List.exists_cons_of_ne_nil hne
    rw [ht] at h; exact absurd h (trailFrom_some L _ y as since)

/-! ## A history read some actions at a time

  Whoever came in later has no copy of the keys of the first actions. They find
  them from the last change on, back from link to link, before they read the
  first piece; and read each piece with all the keys they found. -/

theorem present_early {as : Nat → Holder} {early : List Entry} :
    ∀ {since : List Entry}, Present as (since ++ early) → Present as early := by
  intro since
  induction since with
  | nil => exact id
  | cons _ _ ih => exact fun h => ih h.2

/-- A key had early is still there later. -/
theorem trail_stays (as : Nat → Holder) (early : List Entry) :
    ∀ since : List Entry, ∀ x ∈ trail L as early, x ∈ trail L as (since ++ early) := by
  intro since
  induction since with
  | nil => exact fun _ h => h
  | cons e past ih =>
    intro x hx
    simp only [List.cons_append, trail]
    split
    · exact List.mem_cons_of_mem _ (ih x hx)
    · exact ih x hx

/-- With the keys found in all of a history, any first part of it is read as
    those who were there read it: whoever tells the keys can add wrong ones, and
    that changes nothing. -/
theorem a_piece_is_read_the_same {as : Nat → Holder} {found : List Held}
    {since early : List Entry} (hp : Present as (since ++ early))
    (hf : ∀ x ∈ trail L as (since ++ early), x ∈ found) :
    judged L found early = trail L as early :=
  judged_same L (present_early hp) fun x hx => hf x (trail_stays L as early since x hx)

/-- The keys that somebody finds who has only what is written since a checkpoint
    and is given one key: back from link to link, to the checkpoint's. -/
def walkFrom (n : Nat) : List Entry → Held → List Held
  | [], x => [x]
  | e :: past, x =>
    if x.1 = n + past.length then
      x :: match (e.change.bind Change.back) with
        | some (i, l) => match L.follow x.2 l with
          | some j => walkFrom n past (i, j)
          | none => []
        | none => []
    else walkFrom n past x

theorem trailFrom_before {n : Nat} {kept : Option Held} (hk : ∀ x ∈ kept, x.1 < n)
    (as : Nat → Holder) :
    ∀ since : List Entry, ∀ x ∈ trailFrom L n kept as since, x.1 < n + since.length := by
  intro since
  induction since with
  | nil => intro x hx; exact hk x (by simpa [trailFrom] using hx)
  | cons e past ih =>
    intro x hx
    simp only [trailFrom] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have := ih x hx; simp only [List.length_cons]; omega
    · have := ih x hx; simp only [List.length_cons]; omega

/-- Whoever is let in after a checkpoint finds, from the present key, all the
    members have since then, and last the one that opens the checkpoint. -/
theorem newcomer_opens_it {n : Nat} {kept : Held} (hk : kept.1 < n) {as : Nat → Holder} :
    ∀ {since : List Entry}, (∀ l e r, since = l ++ e :: r → as (n + r.length) ∈ e.holders) →
      ∀ {x : Held} {older : List Held}, trailFrom L n (some kept) as since = x :: older →
        walkFrom L n since x = x :: older ∧ (x :: older).getLast? = some kept := by
  intro since
  induction since with
  | nil =>
    intro _ x older h
    simp only [trailFrom, Option.toList_some, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons e past ih =>
    intro hp x older h
    have here := hp [] e past rfl
    have rest : ∀ l e' r, past = l ++ e' :: r → as (n + r.length) ∈ e'.holders :=
      fun l e' r h => hp (e :: l) e' r (by rw [h]; rfl)
    simp only [trailFrom] at h
    split at h
    · rename_i k ha
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      obtain ⟨c, hc, ha⟩ := Option.bind_eq_some_iff.mp ha
      have made := eq_of_beq ((accepts_iff L here k).mp ha)
      cases ht : trailFrom L n (some kept) as past with
      | nil =>
        exact absurd ht (trailFrom_some L _ kept as past)
      | cons y ys =>
        obtain ⟨h1, h2⟩ := ih rest ht
        refine ⟨?_, by rw [List.getLast?_cons_cons]; exact h2⟩
        rw [ht] at made
        simp only [walkFrom, if_true, hc, Option.bind_some]
        rw [made]
        simp [Change.make, L.follow_link, h1]
    · obtain ⟨h1, h2⟩ := ih rest h
      refine ⟨?_, h2⟩
      have : x.1 ≠ n + past.length := Nat.ne_of_lt
        (trailFrom_before L (kept := some kept) (by intro y hy; cases hy; exact hk) as past x
          (by rw [h]; exact List.mem_cons_self ..))
      simp only [walkFrom, if_neg this, h1]

/-- For whom the last change of key was made, from a checkpoint that says it. -/
def madeForFrom (kept : Option (List Holder)) : List Entry → Option (List Holder)
  | [] => kept
  | e :: past =>
    match e.change with
    | some c => some (c.copies.map (·.1))
    | none => madeForFrom kept past

/-- So the server asks for a new key exactly when it did with the history. -/
theorem made_for_goes_on (since early : List Entry) :
    madeFor (since ++ early) = madeForFrom (madeFor early) since := by
  induction since with
  | nil => rfl
  | cons e past ih =>
    simp only [List.cons_append, madeFor, madeForFrom, ih]
    cases e.change <;> rfl

end

end KelGroups.Sovereign.Locked

namespace KelGroups.Sovereign.Reading

open KelGroups.Sovereign.Locked

/-- What the application has come to after a history is what it comes to from the
    checkpoint's state with what was written since. -/
theorem reads_on {σ π α : Type} {openBody : Key → Nat → Option (Body α)} {print : σ → Nat}
    {p : Program σ π α} (since : List (Option Key × Act π)) :
    ∀ (early : List (Option Key × Act π)) (s : σ),
      read openBody print p s (early ++ since) =
        (read openBody print p s early).bind (read openBody print p · since) := by
  intro early
  induction early with
  | nil => intro s; rfl
  | cons x xs ih =>
    intro s
    simp only [List.cons_append, read, Option.bind_assoc]
    congr 1; funext y; exact ih y.1

end KelGroups.Sovereign.Reading
