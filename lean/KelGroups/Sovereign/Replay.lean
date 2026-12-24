/-
  KelGroups.Sovereign.Replay — replaying a history gives one answer.

  A history is named by its head: two hash-linked chains with the same head are
  the same chain, so whoever replays them, in whatever order the events reached
  them, computes the same group.
-/
import KelGroups.Sovereign.Invariants

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

theorem head_concat (l : List Action) (a : Action) :
    head C (l ++ [a]) = some (C.digest (.ixn a)) := by
  simp [head]

/-- A chain is determined by its head. -/
theorem chain_of_head {l₁ l₂ : List Action} (h₁ : ChainLine C l₁)
    (h₂ : ChainLine C l₂) (h : head C l₁ = head C l₂) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | nil =>
    cases h₂ with
    | nil => rfl
    | one => simp [head] at h
    | snoc => rw [head_concat] at h; simp [head] at h
  | one a _ ha =>
    cases h₂ with
    | nil => simp [head] at h
    | one b _ _ =>
      rw [chain_digest_inj C a b (by simpa [head] using h)]
    | snoc l x b _ _ _ hb =>
      rw [head_concat] at h
      have : a = b := chain_digest_inj C a b (by simpa [head] using h)
      rw [this, hb] at ha; cases ha
  | snoc l x a _ hx _ ha ih =>
    rw [head_concat] at h
    cases h₂ with
    | nil => simp [head] at h
    | one b _ hb =>
      have : a = b := chain_digest_inj C a b (by simpa [head] using h)
      rw [this, hb] at ha; cases ha
    | snoc l' x' b hl' hx' _ hb =>
      rw [head_concat] at h
      have : a = b := chain_digest_inj C a b (Option.some.inj h)
      subst this
      have prev : x = x' :=
        chain_digest_inj C x x' (Option.some.inj (ha.symm.trans hb))
      rw [ih hl' (by simp [head, hx, hx', prev])]

/-- Two histories with the same head give the same group, whichever servers or
    clients hold them. -/
theorem one_answer {skew : Nat} {judge : Judge} {s s' : State}
    (h : Reachable C skew judge s) (h' : Reachable C skew judge s')
    {g g' : GroupId} (same : head C (s.chain g) = head C (s'.chain g')) :
    group C skew (s.chain g) = group C skew (s'.chain g') := by
  rw [chain_of_head C ((inv_reachable C h).chain_line g)
    ((inv_reachable C h').chain_line g') same]

end KelGroups.Sovereign
