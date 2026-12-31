/-
  KelGroups.Sovereign.CheckpointCut — where the history is cut.

  The actions of a group are one line, but a member's change of keys is only in
  their own history: nobody can say whether it came before or after the action of
  somebody else. So two admins who make the checkpoint of the same action could
  make two. The cut is therefore said exactly: of everybody who ever took part,
  their history up to their last action there, or its first event if they never
  acted. What follows that, a change of keys too, is told after the checkpoint,
  with what came later; and who only waits to be let in is not in it.

  Cut so, the checkpoint follows from the action it stands at and from nothing
  else (`one_checkpoint`).
-/
import KelGroups.Sovereign.Checkpoint
import KelGroups.Sovereign.Theorems

namespace KelGroups.Sovereign

open KERI.Crypto

/-- Whether somebody acted in the group or was added to it. -/
def tookPart (chain : List Action) (x : Ident) : Prop :=
  ∃ a ∈ chain, a.signer = x ∨ a.payload = .add x

/-- A state cut as a checkpoint of `gid` is. -/
structure Cut (s : State) (gid : GroupId) : Prop where
  /-- The identities made for the group that are here are those who took part. -/
  who : ∀ x, home (s.kel x) = some gid ↔ tookPart (s.chain gid) x
  /-- What anybody did last is an action of the group, or their first event. -/
  last : ∀ x, home (s.kel x) = some gid → ∀ e, (s.kel x).getLast? = some e →
    (∃ a ∈ s.chain gid, e = .ixn a) ∨ ∃ i, e = .icp i

section
variable {C : Assumptions} {skew : Nat} {judge : Judge}

/-- Who has an action in their history signed it. -/
theorem signer_of {s : State} (h : Reachable C skew judge s) :
    ∀ i a, Event.ixn a ∈ s.kel i → a.signer = i := by
  induction h with
  | refl => intro i a h; cases h
  | tail op _ ih =>
    rename_i t _
    cases op with
    | host e =>
      simp only [step, host]
      split
      · intro i a ha
        by_cases hi : i = e.pfx
        · subst hi; simp [upd] at ha
        · simp only [Option.getD_some, upd, if_neg hi] at ha; exact ih i a ha
      · exact ih
    | rotate r =>
      simp only [step, rotate]
      split
      · intro i a ha
        by_cases hi : i = r.pfx
        · subst hi; simp [upd] at ha; exact ih _ a ha
        · simp only [Option.getD_some, upd, if_neg hi] at ha; exact ih i a ha
      · exact ih
    | admit now b =>
      simp only [step, admit]
      split
      · intro i a ha
        by_cases hi : i = b.signer
        · subst hi
          simp [State.append, upd] at ha
          rcases ha with ha | rfl
          · exact ih _ a ha
          · rfl
        · simp only [Option.getD_some, State.append, upd, if_neg hi] at ha; exact ih i a ha
      · exact ih

/-- A history of one identity is determined by its last event. -/
theorem kel_of_last {l₁ l₂ : List Event} (h₁ : KelLine C l₁) (h₂ : KelLine C l₂)
    (h : l₁.getLast? = l₂.getLast?) : l₁ = l₂ := by
  induction h₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons x xs => simp [List.getLast?_cons] at h
  | one a _ ha =>
    cases h₂ with
    | nil => simp at h
    | one b _ _ => simpa using h
    | snoc l x b _ _ _ hb =>
      have : a = b := by simpa using h
      rw [this, hb] at ha; cases ha
  | snoc l x a _ hx _ ha ih =>
    cases h₂ with
    | nil => simp at h
    | one b _ hb =>
      have : a = b := by simpa using h
      rw [this, hb] at ha; cases ha
    | snoc l' x' b hl' hx' _ hb =>
      have : a = b := by simpa using h
      subst this
      have prev : x = x' := C.digest_inj x x' (Option.some.inj (ha.symm.trans hb))
      rw [ih hl' (by rw [hx, hx', prev])]

/-- Up to any of its events a history is a history. -/
theorem kel_up_to {l : List Event} (h : KelLine C l) :
    ∀ x ∈ l, ∃ q r, l = (q ++ [x]) ++ r ∧ KelLine C (q ++ [x]) := by
  induction h with
  | nil => intro x hx; cases hx
  | one a h1 h2 =>
    intro x hx; simp at hx; subst hx
    exact ⟨[], [], rfl, .one x h1 h2⟩
  | snoc l a b hl hlast h1 h2 ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, r, e, hq⟩ := ih x hx
      exact ⟨q, r ++ [b], by rw [e]; simp, hq⟩
    · simp at hx; subst hx
      exact ⟨l, [], by simp, .snoc l a x hl hlast h1 h2⟩

/-- Two histories of one identity, where each has the last event of the other,
    are the same. -/
theorem same_kel {l₁ l₂ : List Event} (h₁ : KelLine C l₁) (h₂ : KelLine C l₂) {x y : Event}
    (hx : l₁.getLast? = some x) (hy : l₂.getLast? = some y) (hx₂ : x ∈ l₂) (hy₁ : y ∈ l₁) :
    l₁ = l₂ := by
  obtain ⟨q, r, e, hq⟩ := kel_up_to h₂ x hx₂
  obtain ⟨q', r', e', hq'⟩ := kel_up_to h₁ y hy₁
  have a : l₁ = q ++ [x] := kel_of_last h₁ hq (by simp [hx])
  have b : l₂ = q' ++ [y] := kel_of_last h₂ hq' (by simp [hy])
  rw [← a] at e
  rw [← b] at e'
  have : r = [] := by
    have h1 := congrArg List.length e
    have h2 := congrArg List.length e'
    simp only [List.length_append] at h1 h2
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [e, this, List.append_nil]

/-- A history that ends with an inception is that alone. -/
theorem only_icp {l : List Event} (h : KelLine C l) {i : Inception}
    (hl : l.getLast? = some (.icp i)) : l = [.icp i] := by
  cases h with
  | nil => cases hl
  | one a _ _ => simp at hl; rw [hl]
  | snoc l a b _ _ _ hb => simp at hl; subst hl; cases hb

/-- One action, one checkpoint: whoever makes it, from whatever server or copy,
    makes the same. -/
theorem one_checkpoint (K : Keys C) (J : Judged judge) {s t : State}
    (hs : Reachable C skew judge s) (ht : Reachable C skew judge t) {gid : GroupId}
    (cs : Cut s gid) (ct : Cut t gid) (h : head C (s.chain gid) = head C (t.chain gid)) :
    (s.brief K J skew).only gid = (t.brief K J skew).only gid := by
  have is := inv_reachable C hs
  have it := inv_reachable C ht
  have hc : s.chain gid = t.chain gid := chain_of_head C (is.chain_line gid) (it.chain_line gid) h
  have hm : ∀ x, home (s.kel x) = some gid ↔ home (t.kel x) = some gid := by
    intro x; rw [cs.who, ct.who, hc]
  have hk : ∀ x, home (s.kel x) = some gid → s.kel x = t.kel x := by
    intro x hx
    have hx' := (hm x).mp hx
    have some_last : ∀ {l : List Event}, home l = some gid → ∃ e, l.getLast? = some e := by
      intro l hl
      cases l with
      | nil => cases hl
      | cons y ys => exact ⟨_, List.getLast?_cons⟩
    obtain ⟨e, he⟩ := some_last hx
    obtain ⟨e', he'⟩ := some_last hx'
    have mine : ∀ {u : State}, Reachable C skew judge u → ∀ {a : Action}, Event.ixn a ∈ s.kel x ∨
        Event.ixn a ∈ t.kel x → a ∈ u.chain gid → Event.ixn a ∈ u.kel x := by
      intro u hu a ha hin
      have : a.signer = x := by
        rcases ha with ha | ha
        · exact signer_of hs x a ha
        · exact signer_of ht x a ha
      rw [← this]; exact (inv_reachable C hu).chain_in_kel gid a hin
    rcases cs.last x hx e he with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases ct.last x hx' e' he' with ⟨a', ha', rfl⟩ | ⟨i', rfl⟩
    · exact same_kel (is.kel_line x) (it.kel_line x) he he'
        (mine ht (.inl (List.mem_of_getLast? he)) (hc ▸ ha))
        (mine hs (.inr (List.mem_of_getLast? he')) (hc ▸ ha'))
    · have := mine ht (.inl (List.mem_of_getLast? he)) (hc ▸ ha)
      rw [only_icp (it.kel_line x) he'] at this; simp at this
    · have := mine hs (.inr (List.mem_of_getLast? he')) (hc ▸ ha')
      rw [only_icp (is.kel_line x) he] at this; simp at this
    · have e₁ := only_icp (is.kel_line x) he
      have e₂ := only_icp (it.kel_line x) he'
      obtain ⟨p, o⟩ := begun_reachable C hs x i [] e₁
      obtain ⟨p', o'⟩ := begun_reachable C ht x i' [] e₂
      rw [e₁, e₂, C.icp_unique i i' o o' (p.trans p'.symm)]
  simp only [Brief.only, Brief.mk.injEq]
  constructor
  · funext x
    have a := congrFun (brief_madeFor K J skew s gid) x
    have b := congrFun (brief_madeFor K J skew t gid) x
    rw [a, b]
    simp only [madeFor, beq_iff_eq]
    by_cases hx : home (s.kel x) = some gid
    · rw [if_pos hx, if_pos ((hm x).mp hx)]
      simp only [State.brief, hk x hx]
    · rw [if_neg hx, if_neg (fun h => hx ((hm x).mpr h))]
  · funext g
    by_cases hg : g = gid
    · subst hg; simp only [if_true, State.brief, hc]
    · simp only [if_neg hg]

end

end KelGroups.Sovereign
