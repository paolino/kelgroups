/-
  KelGroups.Sovereign.DiskTable — an ordered list with names, line by line on the
  disk.

  The model keeps accounts and purchases in lists, and the order is part of the
  state. On the disk each line is under its name, with a number that says where
  it stands. Nothing else has to be read to change a line, to take one out, or to
  put one first or last.
-/
import KelGroups.Sovereign.Disk

namespace KelGroups.Sovereign.Disk

variable {κ β : Type}

/-- A line of the list: where it stands, its name, what it says. -/
abbrev Row (κ β : Type) := Int × κ × β

/-- The table holds the list: its lines are those of the list, each name once,
    numbered upwards, and all numbers are between the two that are kept. -/
structure Holds (t : κ → Option (Int × β)) (lo hi : Int) (l : List (κ × β)) : Prop where
  rows : ∃ rs : List (Row κ β), l = rs.map (·.2) ∧ rs.Pairwise (·.1 < ·.1) ∧
    (∀ p k v, t k = some (p, v) ↔ (p, k, v) ∈ rs) ∧ ∀ r ∈ rs, lo < r.1 ∧ r.1 < hi

/-- Two lists of rows numbered upwards with the same rows are one list. -/
theorem same_rows : ∀ {a b : List (Row κ β)}, a.Pairwise (·.1 < ·.1) →
    b.Pairwise (·.1 < ·.1) → (∀ r, r ∈ a ↔ r ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr (by simp)) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).mp (by simp)) (by simp)
  | x :: xs, y :: ys, ha, hb, h => by
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp ha
    have ⟨hy, hys⟩ := List.pairwise_cons.mp hb
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with e | e
      · exact e
      rcases List.mem_cons.mp ((h y).mpr (by simp)) with e' | e'
      · exact e'.symm
      have := hy x e; have := hx y e'; omega
    subst e
    congr 1
    refine same_rows hxs hys fun r => ⟨fun m => ?_, fun m => ?_⟩
    · rcases List.mem_cons.mp ((h r).mp (List.mem_cons_of_mem _ m)) with e | e
      · subst e; have := hx r m; omega
      · exact e
    · rcases List.mem_cons.mp ((h r).mpr (List.mem_cons_of_mem _ m)) with e | e
      · subst e; have := hy r m; omega
      · exact e

/-- A table holds one list. -/
theorem Holds.one {t : κ → Option (Int × β)} {lo hi lo' hi' : Int} {l m : List (κ × β)}
    (h : Holds t lo hi l) (h' : Holds t lo' hi' m) : l = m := by
  obtain ⟨a, rfl, ha, ta, _⟩ := h.rows
  obtain ⟨b, rfl, hb, tb, _⟩ := h'.rows
  rw [same_rows ha hb fun ⟨p, k, v⟩ => (ta p k v).symm.trans (tb p k v)]

theorem Holds.empty (lo hi : Int) : Holds (fun _ : κ => (none : Option (Int × β))) lo hi [] :=
  ⟨[], rfl, .nil, by simp, by simp⟩

/-- What is under a name is a line of the list, and the other way round. -/
theorem Holds.mem {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) (k : κ) (v : β) : (∃ p, t k = some (p, v)) ↔ (k, v) ∈ l := by
  obtain ⟨rs, rfl, _, ht, _⟩ := h.rows
  simp [ht]

/-- A name stands once in the list. -/
theorem Holds.once {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) {k : κ} {v w : β} (hv : (k, v) ∈ l) (hw : (k, w) ∈ l) : v = w := by
  obtain ⟨p, a⟩ := (h.mem k v).mpr hv
  obtain ⟨q, b⟩ := (h.mem k w).mpr hw
  rw [a] at b; injection b with b; injection b

theorem Holds.absent {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) {k : κ} (hk : t k = none) (v : β) : (k, v) ∉ l := fun m => by
  obtain ⟨p, a⟩ := (h.mem k v).mpr m
  rw [hk] at a; cases a

variable [DecidableEq κ]

/-- The table with another line under one name, or none. -/
def put (t : κ → Option (Int × β)) (k : κ) (x : Option (Int × β)) : κ → Option (Int × β) :=
  fun j => if j = k then x else t j

/-- A new line at the end. -/
theorem Holds.last {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) (lt : lo < hi) {k : κ} (hk : t k = none) (v : β) :
    Holds (put t k (some (hi, v))) lo (hi + 1) (l ++ [(k, v)]) := by
  obtain ⟨rs, rfl, up, ht, bd⟩ := h.rows
  refine ⟨rs ++ [(hi, k, v)], by simp, ?_, fun p j w => ?_, fun r m => ?_⟩
  · refine List.pairwise_append.mpr ⟨up, by simp, fun a ma b mb => ?_⟩
    rw [List.mem_singleton.mp mb]; exact (bd a ma).2
  · have none : ∀ p w, (p, k, w) ∉ rs := fun p w m => by
      rw [← ht, hk] at m; cases m
    simp only [put, List.mem_append, List.mem_singleton, ← ht]
    split
    · next e => subst e; simp [hk, eq_comm]
    · next e => simp [e]
  · rcases List.mem_append.mp m with m | m
    · have := bd r m; omega
    · rw [List.mem_singleton.mp m]; simp only; omega

/-- A new line before all others. -/
theorem Holds.first {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) (lt : lo < hi) {k : κ} (hk : t k = none) (v : β) :
    Holds (put t k (some (lo, v))) (lo - 1) hi ((k, v) :: l) := by
  obtain ⟨rs, rfl, up, ht, bd⟩ := h.rows
  refine ⟨(lo, k, v) :: rs, by simp, ?_, fun p j w => ?_, fun r m => ?_⟩
  · exact List.pairwise_cons.mpr ⟨fun a ma => (bd a ma).1, up⟩
  · simp only [put, List.mem_cons, ← ht]
    split
    · next e => subst e; simp [hk, eq_comm]
    · next e => simp [e]
  · rcases List.mem_cons.mp m with m | m
    · rw [m]; simp only; omega
    · have := bd r m; omega

/-- A line taken out; the others stay as they stand. -/
theorem Holds.out {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) (k : κ) :
    Holds (put t k none) lo hi (l.filter (fun x => decide (x.1 ≠ k))) := by
  obtain ⟨rs, rfl, up, ht, bd⟩ := h.rows
  refine ⟨rs.filter (fun x => decide (x.2.1 ≠ k)), ?_, up.filter _, fun p j w => ?_,
    fun r m => bd r (List.mem_filter.mp m).1⟩
  · rw [List.filter_map]; rfl
  · simp only [put, List.mem_filter, ← ht]
    split
    · next e => simp [e]
    · next e => simp [e]

/-- A line that says something else, where it stands. -/
theorem Holds.changed {t : κ → Option (Int × β)} {lo hi : Int} {l : List (κ × β)}
    (h : Holds t lo hi l) {k : κ} {p : Int} {v : β} (hk : t k = some (p, v)) (w : β) :
    Holds (put t k (some (p, w))) lo hi
      (l.map fun x => if x.1 = k then (x.1, w) else x) := by
  obtain ⟨rs, rfl, up, ht, bd⟩ := h.rows
  refine ⟨rs.map fun x => if x.2.1 = k then (x.1, x.2.1, w) else x, ?_, ?_, fun q j u => ?_,
    fun r m => ?_⟩
  · simp only [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp]; split <;> rfl
  · refine List.pairwise_map.mpr (up.imp fun {a b} lt => ?_)
    have : ∀ x : Row κ β, (if x.2.1 = k then (x.1, x.2.1, w) else x).1 = x.1 := fun x => by
      split <;> rfl
    rw [this, this]; exact lt
  · simp only [put, List.mem_map]
    split
    · next e =>
      subst e
      constructor
      · intro e; injection e with e; injection e with e₁ e₂; subst e₁; subst e₂
        exact ⟨(p, j, v), (ht p j v).mp hk, by simp⟩
      · rintro ⟨⟨q', j', u'⟩, m, e⟩
        split at e
        · next e' =>
          simp only at e'; subst e'
          injection e with e₁ e₂; injection e₂ with _ e₃; subst e₁; subst e₃
          have := (ht q' j' u').mpr m
          rw [hk] at this; injection this with this; injection this with this; rw [this]
        · next e' => injection e with _ e₂; injection e₂ with e₂; exact absurd e₂ e'
    · next e =>
      rw [ht]
      constructor
      · exact fun m => ⟨_, m, by simp [e]⟩
      · rintro ⟨⟨q', j', u'⟩, m, e'⟩
        split at e'
        · next e₁ =>
          injection e' with _ e₂; injection e₂ with e₂; exact absurd (e₂.symm.trans e₁) e
        · next => rw [← e']; exact m
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    have := bd x mx
    split <;> exact this

end KelGroups.Sovereign.Disk
