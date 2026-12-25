/-
  KelGroups.Sovereign.NeverStalls — from every reachable group, a member with
  no removal of them open can, by their own actions alone, become a present
  admin, and then have any change of the group enacted.

  The member lets every silence and every wait run out, signs, and is then the
  only one present: they elect themselves if they are no admin, and propose and
  approve what they want, signing often enough to stay present until the
  deadline.
-/
import KelGroups.Sovereign.Example
import KelGroups.Sovereign.Invariants

namespace KelGroups.Sovereign

open KERI.Crypto

/-! ## Acting alone -/

/-- `m`'s key works: whatever `m` wants to sign, there is a valid signature. -/
def KeyWorks (C : Assumptions) (m : Ident) : Prop :=
  ∀ gid p payload prev time, ∃ sig, C.sigOk ⟨m, gid, p, payload, prev, time, sig⟩ = true

/-- `t` follows from `s` by admitted actions of `m` in the group `gid`, and by
    nothing else. -/
inductive OwnRun (C : Assumptions) (skew : Nat) (judge : Judge) (m : Ident)
    (gid : GroupId) : State → State → Prop
  | refl (s : State) : OwnRun C skew judge m gid s s
  | step {s s' s'' : State} (now : Nat) (a : Action) : a.signer = m → a.gid = gid →
      admit C skew judge now s a = some s' → OwnRun C skew judge m gid s' s'' →
      OwnRun C skew judge m gid s s''

theorem OwnRun.trans {C : Assumptions} {skew : Nat} {judge : Judge} {m : Ident}
    {gid : GroupId} {s t u : State} (h : OwnRun C skew judge m gid s t)
    (k : OwnRun C skew judge m gid t u) : OwnRun C skew judge m gid s u := by
  induction h with
  | refl => exact k
  | step now a hs hg ha _ ih => exact .step now a hs hg ha (ih k)

/-- A run of one member is a run of the server. -/
theorem OwnRun.steps {C : Assumptions} {skew : Nat} {judge : Judge} {m : Ident}
    {gid : GroupId} {s t : State} (h : OwnRun C skew judge m gid s t) :
    Steps C skew judge s t := by
  induction h with
  | refl => exact .refl _
  | step now a _ _ ha _ ih =>
    refine steps_trans C (.tail (.admit now a) (.refl _)) ?_
    rename_i s₀ s₁ _ _ _ _
    have e : Sovereign.step C skew judge s₀ (.admit now a) = s₁ := by
      simp [Sovereign.step, ha]
    rw [e]; exact ih

/-! ## Proposals nobody has a say in -/

/-- A proposal that nothing but a new approval can move, and that would not
    remove `m`. -/
structure Idle (m : Ident) (p : Proposal) : Prop where
  approvals : p.approvals = []
  due : p.due = none
  safe : p.mutation ≠ .remove m

theorem counted_none {B : List Ident} {p : Proposal} {own : Bool}
    (h : p.approvals = []) : counted B p own = 0 := by
  simp [counted, h]

theorem majority_pos {l : List Ident} (h : l.isEmpty = false) :
    1 ≤ majority l.length := by
  cases l with
  | nil => cases h
  | cons x xs => unfold majority; simp; omega

theorem reaches_none {B : List Ident} {own : Bool} {p : Proposal}
    (h : p.approvals = []) : reaches B own p = false := by
  unfold reaches
  cases hb : B.isEmpty
  · have := majority_pos hb
    simp [counted_none h]; omega
  · rfl

theorem passesFull_none {g : Group} {p : Proposal} (h : p.approvals = []) :
    passesFull g p = false := by
  unfold passesFull
  cases hb : (g.withSay p.mutation g.admins).isEmpty
  · have := majority_pos hb
    simp [counted_none h]; omega
  · simp

theorem passesPresent_none {g : Group} {p : Proposal} (h : p.approvals = []) :
    passesPresent g p = false := by
  unfold passesPresent
  split <;> simp [reaches_none h]

theorem mark_idle {m : Ident} {skew : Nat} {g : Group} {t : Nat} {p : Proposal}
    (h : Idle m p) : mark skew g t p = p := by
  unfold mark
  rw [passesPresent_none h.approvals]
  cases p
  simp only [Bool.false_eq_true, if_false]
  have := h.due
  simp only at this
  subst this
  rfl

theorem enactFull_none {t n : Nat} {acc : Group × List Happening}
    (h : ∀ p ∈ acc.1.proposals, passesFull acc.1 p = false) : enactFull t n acc = acc := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold enactFull
    split
    · rfl
    · rename_i p hp
      have := List.find?_some hp
      rw [h p (List.mem_of_find?_eq_some hp)] at this
      cases this

theorem filter_only {l : List Ident} {f : Ident → Bool} {m : Ident} (nd : l.Nodup)
    (hm : m ∈ l) (hf : f m = true) (ho : ∀ x ∈ l, f x = true → x = m) :
    l.filter f = [m] := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    by_cases hx : x = m
    · subst hx
      have : xs.filter f = [] := by
        refine List.filter_eq_nil_iff.mpr fun y hy hfy => ?_
        exact hnd.1 (ho y (List.mem_cons_of_mem _ hy) hfy ▸ hy)
      simp [hf, this]
    · have hfx : f x = false := by
        cases h : f x with
        | false => rfl
        | true => exact absurd (ho x List.mem_cons_self h) hx
      rw [List.filter_cons_of_neg (by simp [hfx])]
      exact ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm hx))
        fun y hy => ho y (List.mem_cons_of_mem _ hy)

theorem see_again {g : Group} {x : Ident} {t : Nat} (h : g.here x = true) :
    g.see x t = { g with seen := upd g.seen x t } := by
  have : upd g.here x true = g.here := by
    funext j
    by_cases hj : j = x
    · subst hj; simp [h]
    · simp [upd_other _ _ hj]
  unfold Group.see
  rw [this]

/-! ## What enacting does -/

theorem hush_keeps (g : Group) (t : Nat) (who : List Ident) :
    (hush g t who).1.members = g.members ∧ (hush g t who).1.admins = g.admins ∧
    (hush g t who).1.config = g.config ∧ (hush g t who).1.seen = g.seen ∧
    (hush g t who).1.proposals.length = g.proposals.length := by
  unfold hush
  split <;> simp

theorem hush_here (g : Group) (t : Nat) (who : List Ident) (x : Ident) :
    (hush g t who).1.here x = (g.here x && !who.contains x) := by
  unfold hush
  split
  · rename_i h
    have : who = [] := by simpa using h
    simp [this]
  · rfl

/-- Nobody stays present past their period once new settings take over. -/
theorem lapse_present {g : Group} {t : Nat} {x : Ident}
    (h : x ∈ (lapse g t).1.presentMembers) :
    t ≤ (lapse g t).1.seen x + (lapse g t).1.config.silence := by
  unfold lapse at h ⊢
  obtain ⟨_, _, hc, hs, _⟩ := hush_keeps g t
    (g.presentMembers.filter fun y => decide (g.seen y + g.config.silence < t))
  rw [hs, hc]
  unfold Group.presentMembers at h
  obtain ⟨hmem, hhere⟩ := List.mem_filter.mp h
  rw [(hush_keeps _ _ _).1] at hmem
  rw [hush_here, Bool.and_eq_true] at hhere
  refine Nat.le_of_not_lt fun hlt => ?_
  have : x ∈ g.presentMembers.filter fun y => decide (g.seen y + g.config.silence < t) :=
    List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨hmem, hhere.1⟩, by simpa using hlt⟩
  have c := List.contains_iff_mem.mpr this
  unfold Group.presentMembers at c
  rw [c] at hhere
  exact Bool.noConfusion hhere.2

theorem validAt_proposals (g : Group) (ps : List Proposal) (m : Mutation) :
    m.validAt { g with proposals := ps } = m.validAt g := by
  cases m <;> rfl

theorem hush_place (g : Group) (t : Nat) (who : List Ident) :
    (hush g t who).1.place = g.place := by
  unfold hush; split <;> rfl

/-- What a change has done once it is enacted. -/
def Effect (g : Group) : Mutation → Prop
  | .remove x => x ∉ g.members
  | .grant x => x ∈ g.admins
  | .revoke x => x ∉ g.admins
  | .configure c => g.config = c
  | .elect x => x ∈ g.admins
  | .move a => g.place = some a

theorem effect_congr {g g' : Group} (hm : g'.members = g.members)
    (ha : g'.admins = g.admins) (hc : g'.config = g.config) (hp : g'.place = g.place)
    {m : Mutation}
    (h : Effect g m) : Effect g' m := by
  cases m <;> simp only [Effect, hm, ha, hc, hp] at h ⊢ <;> exact h

/-- A valid proposal, enacted: the roster and settings are those its change
    makes. -/
theorem enact_valid {g : Group} {t : Nat} {p : Proposal}
    (hv : p.mutation.validAt g = true) :
    let g₁ := p.mutation.apply
      { g with proposals := g.proposals.filter (·.id != p.id) } t
    (enact g t p).1 = (lapse (cleanup g₁) t).1 := by
  unfold enact
  simp only [validAt_proposals, hv, if_true]

theorem effect_enact {g : Group} {t : Nat} {p : Proposal}
    (hv : p.mutation.validAt g = true) : Effect (enact g t p).1 p.mutation := by
  rw [enact_valid hv]
  unfold lapse
  refine effect_congr (hush_keeps _ _ _).1 (hush_keeps _ _ _).2.1 (hush_keeps _ _ _).2.2.1
    (hush_place _ _ _) ?_
  cases p.mutation with
  | remove x => simp [Effect, cleanup, Mutation.apply]
  | grant x => exact List.mem_cons_self
  | revoke x => simp [Effect, cleanup, Mutation.apply]
  | configure c => rfl
  | move a => rfl
  | elect x => exact List.mem_cons_self

/-- Enacting a proposal that would not remove `m` leaves `m` a member. -/
theorem enact_member {g : Group} {t : Nat} {p : Proposal} {m : Ident}
    (hm : m ∈ g.members) (hs : p.mutation ≠ .remove m) : m ∈ (enact g t p).1.members := by
  unfold enact
  simp only
  split
  · rw [show ∀ h : Group, (lapse (cleanup h) t).1.members = h.members from
      fun h => (hush_keeps _ _ _).1]
    cases hp : p.mutation with
    | remove x =>
      refine List.mem_filter.mpr ⟨hm, ?_⟩
      have : m ≠ x := fun e => hs (by rw [hp, e])
      simpa using this
    | grant x => exact hm
    | revoke x => exact hm
    | configure c => exact hm
    | move a => exact hm
    | elect x => exact hm
  · exact hm

theorem enactFull_member {t : Nat} {m : Ident} :
    ∀ (n : Nat) (acc : Group × List Happening), m ∈ acc.1.members →
      (∀ p ∈ acc.1.proposals, p.mutation ≠ .remove m) →
      m ∈ (enactFull t n acc).1.members := by
  intro n
  induction n with
  | zero => intro acc hm _; exact hm
  | succ n ih =>
    intro acc hm hs
    unfold enactFull
    split
    · exact hm
    · rename_i p hp
      have hpm := List.mem_of_find?_eq_some hp
      refine ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2)
        (enact_member hm (hs p hpm)) fun q hq => ?_
      obtain ⟨r, hr, k⟩ := (later_enact (t := t) hpm).proposals q hq
      rw [k.mutation]; exact hs r hr

theorem enact_seen (g : Group) (t : Nat) (p : Proposal) (x : Ident) :
    (enact g t p).1.seen x = g.seen x ∨ (enact g t p).1.seen x = t := by
  unfold enact
  simp only
  split
  · rw [show ∀ h : Group, (lapse (cleanup h) t).1.seen = h.seen from
      fun h => (hush_keeps _ _ _).2.2.2.1]
    cases p.mutation with
    | grant y =>
      by_cases hx : x = y
      · subst hx; exact .inr (upd_same _ _ _)
      · exact .inl (upd_other _ _ hx)
    | elect y =>
      by_cases hx : x = y
      · subst hx; exact .inr (upd_same _ _ _)
      · exact .inl (upd_other _ _ hx)
    | remove y => exact .inl rfl
    | revoke y => exact .inl rfl
    | configure c => exact .inl rfl
    | move a => exact .inl rfl
  · exact .inl rfl

theorem enactFull_seen {t H : Nat} (ht : t ≤ H) :
    ∀ (n : Nat) (acc : Group × List Happening), (∀ x, x ∈ acc.1.members → acc.1.seen x ≤ H) →
      ∀ x, x ∈ (enactFull t n acc).1.members → (enactFull t n acc).1.seen x ≤ H := by
  intro n
  induction n with
  | zero => intro acc h; exact h
  | succ n ih =>
    intro acc h
    unfold enactFull
    split
    · exact h
    · rename_i p hp
      refine ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2) fun x hx => ?_
      have hx' := (later_enact (t := t) (List.mem_of_find?_eq_some hp)).members x hx
      rcases enact_seen acc.1 t p x with e | e
      · show (enact acc.1 t p).1.seen x ≤ H
        rw [e]; exact h x hx'
      · show (enact acc.1 t p).1.seen x ≤ H
        rw [e]; exact ht

/-! ## Time runs out -/

/-- What decreases with everything that happens by itself. -/
def pending (g : Group) : Nat := 2 * g.proposals.length + g.presentMembers.length

theorem length_filter_lt {α : Type} {f : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l) (hf : f x = false) : (l.filter f).length < l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.filter_cons_of_neg (by simp [hf])]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have := ih hx
      cases h : f y
      · rw [List.filter_cons_of_neg (by simp [h])]
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_pos h]
        simp only [List.length_cons]; omega

theorem length_filter_upd {f : Nat → Bool} {x : Nat} :
    ∀ {l : List Nat}, l.Nodup →
      (l.filter (upd f x true)).length ≤ (l.filter f).length + 1 := by
  intro l
  induction l with
  | nil => intro _; exact Nat.zero_le _
  | cons y ys ih =>
    intro nd
    have hnd := List.nodup_cons.mp nd
    by_cases hy : y = x
    · subst hy
      have : ys.filter (upd f y true) = ys.filter f := by
        refine List.filter_congr fun z hz => upd_other _ _ ?_
        rintro rfl; exact hnd.1 hz
      rw [List.filter_cons_of_pos (upd_same _ _ _), this]
      have : (ys.filter f).length ≤ ((y :: ys).filter f).length :=
        (List.Sublist.filter f (List.sublist_cons_self y ys)).length_le
      simp only [List.length_cons]; omega
    · have e : upd f x true y = f y := upd_other _ _ hy
      have := ih hnd.2
      cases h : f y
      · rw [List.filter_cons_of_neg (by simp [e, h]),
          List.filter_cons_of_neg (by simp [h])]
        exact this
      · rw [List.filter_cons_of_pos (by rw [e, h]), List.filter_cons_of_pos h]
        simp only [List.length_cons]; omega

theorem hush_present_le (g : Group) (t : Nat) (who : List Ident) :
    (hush g t who).1.presentMembers.length ≤ g.presentMembers.length := by
  unfold Group.presentMembers
  rw [(hush_keeps _ _ _).1]
  have : (hush g t who).1.here = fun x => g.here x && !who.contains x :=
    funext (hush_here g t who)
  rw [this, ← List.filter_filter]
  exact (List.Sublist.filter g.here List.filter_sublist).length_le

theorem apply_present_le {g : Group} (nd : g.members.Nodup) (t : Nat) (m : Mutation) :
    (m.apply g t).presentMembers.length ≤ g.presentMembers.length + 1 := by
  cases m with
  | remove x =>
    have : ((g.members.filter (· != x)).filter g.here).length ≤
        (g.members.filter g.here).length :=
      (List.Sublist.filter g.here List.filter_sublist).length_le
    exact Nat.le_succ_of_le this
  | grant x => exact length_filter_upd nd
  | revoke x => exact Nat.le_succ _
  | configure c => exact Nat.le_succ _
  | move a => exact Nat.le_succ _
  | elect x => exact length_filter_upd nd

theorem enact_pending {g : Group} {t : Nat} {p : Proposal} (s : Sound g)
    (hp : p ∈ g.proposals) : pending (enact g t p).1 < pending g := by
  have shorter : (g.proposals.filter (·.id != p.id)).length < g.proposals.length :=
    length_filter_lt hp (by simp)
  unfold enact
  simp only
  split
  · generalize hg₁ : p.mutation.apply
      { g with proposals := g.proposals.filter (·.id != p.id) } t = g₁
    have len : g₁.proposals.length < g.proposals.length := by
      rw [← hg₁, apply_proposals]; exact shorter
    have pres : g₁.presentMembers.length ≤ g.presentMembers.length + 1 := by
      rw [← hg₁]
      exact apply_present_le
        (g := { g with proposals := g.proposals.filter (·.id != p.id) })
        s.members_nodup t p.mutation
    have len' : (lapse (cleanup g₁) t).1.proposals.length ≤ g₁.proposals.length := by
      unfold lapse
      rw [(hush_keeps _ _ _).2.2.2.2]
      show ((g₁.proposals.filter (keeps g₁)).map _).length ≤ _
      rw [List.length_map]
      exact List.length_filter_le _ _
    have pres' : (lapse (cleanup g₁) t).1.presentMembers.length ≤
        g₁.presentMembers.length := by
      unfold lapse
      exact hush_present_le _ _ _
    show pending (lapse (cleanup g₁) t).1 < pending g
    unfold pending; omega
  · show 2 * (g.proposals.filter (·.id != p.id)).length + g.presentMembers.length <
      pending g
    unfold pending; omega

theorem enactFull_pending {t : Nat} :
    ∀ (n : Nat) (acc : Group × List Happening), Sound acc.1 →
      pending (enactFull t n acc).1 ≤ pending acc.1 := by
  intro n
  induction n with
  | zero => intro acc _; exact Nat.le_refl _
  | succ n ih =>
    intro acc s
    unfold enactFull
    split
    · exact Nat.le_refl _
    · rename_i p hp
      have hpm := List.mem_of_find?_eq_some hp
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt
        (ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2)
          ((later_enact hpm).sound s))
        (enact_pending s hpm))

theorem tick_pending {skew : Nat} {g : Group} {now t i : Nat} {k : Tick}
    (s : Sound g) (h : nextTick g now t = some (i, k)) :
    pending (tick skew g i k).1 < pending g := by
  have same : pending (tick skew g i k).1 = pending (settle g i k).1 := by
    have len : (tick skew g i k).1.proposals.length =
        (settle g i k).1.proposals.length := start_length ..
    have here : (tick skew g i k).1.presentMembers =
        (settle g i k).1.presentMembers := rfl
    unfold pending
    rw [len, here]
  rw [same]
  rcases nextTick_some h with ⟨who, rfl, hne, hin, _⟩ | ⟨p, rfl, hp⟩
  · show pending (hush g i who).1 < pending g
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    have hyp : y ∈ g.presentMembers := (mem_silences.mp (hin y hy)).1
    have lt : (hush g i who).1.presentMembers.length < g.presentMembers.length := by
      unfold Group.presentMembers
      rw [(hush_keeps _ _ _).1]
      have : (hush g i who).1.here = fun x => g.here x && !who.contains x :=
        funext (hush_here g i who)
      rw [this]
      have e : g.members.filter (fun x => g.here x && !who.contains x) =
          (g.members.filter g.here).filter (fun x => !who.contains x) := by
        rw [List.filter_filter]
        exact List.filter_congr fun x _ => Bool.and_comm _ _
      rw [e]
      exact length_filter_lt hyp (by simpa using hy)
    have len := (hush_keeps g i who).2.2.2.2
    unfold pending; omega
  · have hpm := (mem_deadlines.mp hp).1
    exact Nat.lt_of_le_of_lt (enactFull_pending _ _ ((later_enact hpm).sound s))
      (enact_pending s hpm)

/-! ### Approvals that stand for somebody who has not come back -/

/-- Every approval is of somebody among those it can count for. -/
def Cleaned (g : Group) : Prop :=
  ∀ p ∈ g.proposals, ∀ x ∈ p.approvals,
    x ∈ (if p.mutation.isElect then g.members else g.admins)

theorem cleaned_cleanup (g : Group) : Cleaned (cleanup g) := by
  intro q hq x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2

theorem cleaned_hush {g : Group} (c : Cleaned g) (i : Nat) (who : List Ident) :
    Cleaned (hush g i who).1 := by
  intro q hq x hx
  rw [(hush_keeps _ _ _).1, (hush_keeps _ _ _).2.1]
  obtain ⟨p, hp, k⟩ := (later_hush g i who).proposals q hq
  rw [k.mutation]; exact c p hp x (k.approvals x hx)

theorem cleaned_enact {g : Group} (c : Cleaned g) (i : Nat) (p : Proposal) :
    Cleaned (enact g i p).1 := by
  unfold enact
  simp only
  split
  · exact cleaned_hush (cleaned_cleanup _) _ _
  · intro q hq x hx
    exact c q (List.mem_filter.mp hq).1 x hx

theorem cleaned_enactFull (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening), Cleaned acc.1 →
      Cleaned (enactFull t n acc).1 := by
  intro n
  induction n with
  | zero => intro _ c; exact c
  | succ n ih =>
    intro acc c
    unfold enactFull
    split
    · exact c
    · rename_i p _
      exact ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2)
        (cleaned_enact c t p)

theorem cleaned_settle {g : Group} (c : Cleaned g) (i : Nat) (k : Tick) :
    Cleaned (settle g i k).1 := by
  cases k with
  | silence who => exact cleaned_hush c i who
  | deadline p => exact cleaned_enactFull i _ _ (cleaned_enact c i p)

theorem cleaned_tick {skew : Nat} {g : Group} (c : Cleaned g) (i : Nat) (k : Tick) :
    Cleaned (tick skew g i k).1 := by
  intro q hq x hx
  obtain ⟨p, hp, e⟩ := mem_start hq
  have same : q.approvals = p.approvals ∧ q.mutation = p.mutation := by
    subst e; split <;> exact ⟨rfl, rfl⟩
  rw [same.2]
  exact cleaned_settle c i k p hp x (same.1 ▸ hx)

/-- A vote that takes effect gives a new sign of presence to nobody whose
    approval is still standing. -/
theorem enact_unseen {g : Group} (c : Cleaned g) (i : Nat) (p : Proposal) :
    ∀ q ∈ (enact g i p).1.proposals, ∀ x ∈ q.approvals,
      (enact g i p).1.seen x = g.seen x := by
  intro q hq x hx
  unfold enact at hq ⊢
  simp only at hq ⊢
  split at hq <;> rename_i valid
  · rw [if_pos valid]
    have seen : ∀ h : Group, (lapse (cleanup h) i).1.seen = h.seen :=
      fun h => (hush_keeps _ _ _).2.2.2.1
    show (lapse (cleanup _) i).1.seen x = g.seen x
    rw [seen]
    obtain ⟨q₁, hq₁, k₁⟩ := (later_lapse _ i).proposals q hq
    have hx₁ := k₁.approvals x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq₁
    obtain ⟨hrm, keeps_r⟩ := List.mem_filter.mp hr
    have old : r ∈ g.proposals := by
      rw [apply_proposals] at hrm
      exact (List.mem_filter.mp hrm).1
    have had : x ∈ r.approvals := (List.mem_filter.mp hx₁).1
    have fresh : ∀ y, (p.mutation = .grant y ∨ p.mutation = .elect y) → x = y → False := by
      intro y hy e
      subst e
      have outside : x ∉ g.admins := by
        rcases hy with hy | hy <;> rw [hy] at valid <;>
          simp [Mutation.validAt] at valid <;> first
          | exact valid.1.2
          | exact valid.1.1.1.2
      have promoted : x ∈ (p.mutation.apply
            { g with proposals := g.proposals.filter (·.id != p.id) } i).admins ∧
          (p.mutation.apply
            { g with proposals := g.proposals.filter (·.id != p.id) } i).here x = true := by
        rcases hy with hy | hy <;> rw [hy] <;>
          exact ⟨List.mem_cons_self .., (see_here _ x x i).mpr (.inl rfl)⟩
      cases hel : r.mutation.isElect with
      | true =>
        unfold keeps at keeps_r
        simp only [hel, if_true, Bool.and_eq_true, List.isEmpty_iff] at keeps_r
        have : x ∈ (p.mutation.apply
            { g with proposals := g.proposals.filter (·.id != p.id) } i).presentAdmins :=
          List.mem_filter.mpr promoted
        rw [keeps_r.2] at this; cases this
      | false =>
        have := c r old x had
        rw [hel] at this
        exact outside this
    cases hm : p.mutation with
    | grant y => exact upd_other _ _ fun e => fresh y (.inl hm) e
    | elect y => exact upd_other _ _ fun e => fresh y (.inr hm) e
    | remove y => rfl
    | revoke y => rfl
    | configure cfg => rfl
    | move a => rfl
  · rw [if_neg valid]

theorem enactFull_unseen (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening), Cleaned acc.1 →
      ∀ q ∈ (enactFull t n acc).1.proposals, ∀ x ∈ q.approvals,
        (enactFull t n acc).1.seen x = acc.1.seen x := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; rfl
  | succ n ih =>
    intro acc c
    unfold enactFull
    split
    · intro _ _ _ _; rfl
    · rename_i p _
      intro q hq x hx
      let r := enact acc.1 t p
      have c' : Cleaned r.1 := cleaned_enact c t p
      obtain ⟨q', hq', k⟩ :=
        (later_enactFull t n (r.1, acc.2 ++ r.2)).proposals q hq
      exact (ih (r.1, acc.2 ++ r.2) c' q hq x hx).trans
        (enact_unseen c t p q' hq' x (k.approvals x hx))

theorem settle_unseen {g : Group} (c : Cleaned g) (i : Nat) (k : Tick) :
    ∀ q ∈ (settle g i k).1.proposals, ∀ x ∈ q.approvals,
      (settle g i k).1.seen x = g.seen x := by
  cases k with
  | silence who =>
    intro _ _ x _
    exact congrFun (hush_keeps _ _ _).2.2.2.1 x
  | deadline p =>
    intro q hq x hx
    obtain ⟨q', hq', k'⟩ := (later_enactFull i _ (enact g i p)).proposals q hq
    exact (enactFull_unseen i _ _ (cleaned_enact c i p) q hq x hx).trans
      (enact_unseen c i p q' hq' x (k'.approvals x hx))

theorem nextTick_le_silences {g : Group} {now t i : Nat} {k : Tick}
    (h : nextTick g now t = some (i, k)) : ∀ e ∈ silences g now t, i ≤ e.1 := by
  intro e he
  unfold nextTick at h
  simp only at h
  split at h
  · rename_i s d hq hd
    obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp hq
    split at h
    · rename_i hlt
      cases h
      have := earliest_le hs e he
      simp at hlt
      omega
    · cases h; exact earliest_le hs e he
  · rename_i s hq hd
    obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp hq
    cases h
    exact earliest_le hs e he
  · rename_i d hq hd
    cases h
    rw [earliest_eq_none (Option.map_eq_none_iff.mp hq)] at he
    cases he
  · cases h

/-- What a group that nobody signs in keeps while time runs: `m` keeps their
    place, and an approval that still stands is of somebody last seen by `H`,
    who is silent after `H + S + 1`. -/
structure Fading (m : Ident) (H S t now : Nat) (g : Group) : Prop where
  sound : Sound g
  cleaned : Cleaned g
  member : m ∈ g.members
  safe : ∀ p ∈ g.proposals, p.mutation ≠ .remove m
  now_le : now ≤ t
  seen : ∀ x ∈ g.members, g.seen x ≤ t
  silence : g.config.silence ≤ S
  proposed : ∀ p ∈ g.proposals, ∀ c, p.mutation = .configure c → c.silence ≤ S
  stale : ∀ p ∈ g.proposals, ∀ x ∈ p.approvals, g.seen x ≤ H ∧ now ≤ H + S + 1

theorem approver_present {g : Group} (s : Sound g) (c : Cleaned g) {p : Proposal}
    (hp : p ∈ g.proposals) {x : Ident} (hx : x ∈ p.approvals) :
    x ∈ g.presentMembers := by
  refine List.mem_filter.mpr ⟨?_, s.approvals_here p hp x hx⟩
  have := c p hp x hx
  split at this
  · exact this
  · exact s.admins_members x this

theorem fading_tick {skew : Nat} {m : Ident} {H S t now i : Nat} {g : Group}
    {k : Tick} (w : Fading m H S t now g) (h : nextTick g now t = some (i, k)) :
    Fading m H S t i (tick skew g i k).1 := by
  have later := later_settle h
  have aged := aged_tick (skew := skew) h
  have hit := nextTick_le h
  have member : m ∈ (settle g i k).1.members ∧
      ∀ x ∈ (settle g i k).1.members, (settle g i k).1.seen x ≤ t := by
    rcases nextTick_some h with ⟨who, rfl, _⟩ | ⟨p, rfl, hp⟩
    · refine ⟨?_, ?_⟩
      · show m ∈ (hush g i who).1.members
        rw [(hush_keeps _ _ _).1]; exact w.member
      · show ∀ x ∈ (hush g i who).1.members, (hush g i who).1.seen x ≤ t
        rw [(hush_keeps _ _ _).1, (hush_keeps _ _ _).2.2.2.1]; exact w.seen
    · have hpm := (mem_deadlines.mp hp).1
      have le₁ := later_enact (t := i) hpm
      refine ⟨?_, ?_⟩
      · refine enactFull_member _ _ (enact_member w.member (w.safe p hpm)) fun q hq => ?_
        obtain ⟨r, hr, kr⟩ := le₁.proposals q hq
        rw [kr.mutation]; exact w.safe r hr
      · refine enactFull_seen hit _ _ fun x hx => ?_
        rcases enact_seen g i p x with e | e
        · show (enact g i p).1.seen x ≤ t
          rw [e]; exact w.seen x (le₁.members x hx)
        · show (enact g i p).1.seen x ≤ t
          rw [e]; exact hit
  refine
    { sound := aged.sound w.sound
      cleaned := cleaned_tick w.cleaned i k
      member := member.1
      safe := fun q hq => ?_
      now_le := hit
      seen := member.2
      silence := ?_
      proposed := fun q hq c hc => ?_
      stale := fun q hq x hx => ?_ }
  · obtain ⟨p, hp, kp, _⟩ := aged.proposals q hq
    have e : q.mutation = p.mutation := kp.mutation
    rw [e]; exact w.safe p hp
  · rcases aged.config with e | ⟨p, hp, e⟩
    · rw [e]; exact w.silence
    · exact w.proposed p hp _ e
  · obtain ⟨p, hp, kp, _⟩ := aged.proposals q hq
    have e : q.mutation = p.mutation := kp.mutation
    exact w.proposed p hp c (e ▸ hc)
  · obtain ⟨r, hr, e⟩ := mem_start hq
    have hxr : x ∈ r.approvals := by
      have : q.approvals = r.approvals := by subst e; split <;> rfl
      exact this ▸ hx
    obtain ⟨p, hp, kp⟩ := later.proposals r hr
    have hxp := kp.approvals x hxr
    obtain ⟨seen, early⟩ := w.stale p hp x hxp
    refine ⟨?_, ?_⟩
    · show (settle g i k).1.seen x ≤ H
      rw [settle_unseen w.cleaned i k r hr x hxr]; exact seen
    · have present := approver_present w.sound w.cleaned hp hxp
      have low := w.silence
      by_cases soon : max now (g.seen x + g.config.silence + 1) ≤ t
      · have := nextTick_le_silences h _
          (mem_silences.mpr ⟨present, rfl, soon⟩)
        simp only at this
        omega
      · omega

theorem fading_advanceFrom {skew : Nat} {m : Ident} {H S t : Nat} :
    ∀ (n now : Nat) (g : Group), Fading m H S t now g → pending g ≤ n →
      ∃ now', Fading m H S t now' (advanceFrom skew t n now g).1 ∧
        nextTick (advanceFrom skew t n now g).1 now' t = none := by
  intro n
  induction n with
  | zero =>
    intro now g w hn
    refine ⟨now, w, ?_⟩
    have hp : g.proposals = [] := List.length_eq_zero_iff.mp (by unfold pending at hn; omega)
    have hm : g.presentMembers = [] :=
      List.length_eq_zero_iff.mp (by unfold pending at hn; omega)
    show nextTick g now t = none
    simp [nextTick, silences, deadlines, hp, hm, earliest]
  | succ n ih =>
    intro now g w hn
    unfold advanceFrom
    split
    · rename_i h
      exact ⟨now, w, h⟩
    · rename_i i k h
      have := tick_pending (skew := skew) w.sound h
      exact ih i _ (fading_tick w h) (by omega)

theorem fuel_enough {g : Group} {m : Ident} (hm : m ∈ g.members) :
    pending g ≤ (g.proposals.length + 1) * (g.members.length + 1) := by
  have h0 : 0 < g.members.length := List.length_pos_of_mem hm
  have hle : g.presentMembers.length ≤ g.members.length := List.length_filter_le _ _
  have := Nat.le_mul_of_pos_right g.proposals.length h0
  unfold pending
  rw [Nat.add_mul, Nat.mul_add]
  omega

/-- Run past `H + S + 1` with nobody signing, and no approval is left standing,
    while `m` is still a member. -/
theorem fade {skew : Nat} {m : Ident} {H S t : Nat} {g : Group}
    (w : Fading m H S t g.last g) (hfar : H + S + 2 ≤ t) :
    ∃ now, Fading m H S t now (advance skew g t).1 ∧
      ∀ p ∈ (advance skew g t).1.proposals, p.approvals = [] := by
  obtain ⟨now', w', quiet⟩ :=
    fading_advanceFrom (skew := skew) _ _ _ w (fuel_enough w.member)
  refine ⟨now', w', fun p hp => ?_⟩
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  obtain ⟨seen, early⟩ := w'.stale p hp x hx
  have present := approver_present w'.sound w'.cleaned hp hx
  have low := w'.silence
  obtain ⟨hs, _⟩ := nextTick_none quiet
  have : (max now' ((advance skew g t).1.seen x +
        (advance skew g t).1.config.silence + 1), x) ∈
      silences (advance skew g t).1 now' t := by
    refine mem_silences.mpr ⟨present, rfl, ?_⟩
    unfold advance
    omega
  unfold advance at this
  rw [hs] at this; cases this

/-! ### Nothing approved and nothing waiting -/

/-- The bounds a group with nothing approved and nothing waiting stays within
    while time runs: `m` keeps their place, no sign of presence is past `H`, and
    no period, in force or proposed, is longer than `S`. -/
structure Waking (m : Ident) (H S t now : Nat) (g : Group) : Prop where
  sound : Sound g
  member : m ∈ g.members
  safe : ∀ p ∈ g.proposals, p.mutation ≠ .remove m
  now_le : now ≤ t
  seen : ∀ x ∈ g.members, g.seen x ≤ H
  silence : g.config.silence ≤ S
  proposed : ∀ p ∈ g.proposals, ∀ c, p.mutation = .configure c → c.silence ≤ S
  idle : ∀ p ∈ g.proposals, p.approvals = [] ∧ p.due = none

theorem waking_tick {skew : Nat} {m : Ident} {H S t now i : Nat} {g : Group}
    {k : Tick} (w : Waking m H S t now g) (h : nextTick g now t = some (i, k)) :
    Waking m H S t i (tick skew g i k).1 := by
  have later := later_settle h
  have hit := nextTick_le h
  have silent : ∃ who, k = .silence who := by
    rcases nextTick_some h with ⟨who, e, _⟩ | ⟨p, _, hp⟩
    · exact ⟨who, e⟩
    · obtain ⟨hpm, d, hd, _⟩ := mem_deadlines.mp hp
      rw [(w.idle p hpm).2] at hd; cases hd
  obtain ⟨who, rfl⟩ := silent
  have idle : ∀ q ∈ (hush g i who).1.proposals, q.approvals = [] ∧ q.due = none := by
    intro q hq
    obtain ⟨p, hp, kp⟩ := (later_hush g i who).proposals q hq
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, kp.due.trans (w.idle p hp).2⟩
    have := kp.approvals x hx
    rw [(w.idle p hp).1] at this; cases this
  have same : (tick skew g i (.silence who)).1 = (hush g i who).1 :=
    start_eq_self fun q hq _ => passesPresent_none (idle q hq).1
  rw [same]
  refine
    { sound := later.sound w.sound
      member := by rw [(hush_keeps _ _ _).1]; exact w.member
      safe := fun q hq => ?_
      now_le := hit
      seen := by rw [(hush_keeps _ _ _).1, (hush_keeps _ _ _).2.2.2.1]; exact w.seen
      silence := ?_
      proposed := fun q hq c hc => ?_
      idle := idle }
  · obtain ⟨p, hp, kp⟩ := (later_hush g i who).proposals q hq
    rw [kp.mutation]; exact w.safe p hp
  · rcases (later_hush g i who).config with e | ⟨p, hp, e⟩
    · rw [e]; exact w.silence
    · exact w.proposed p hp _ e
  · obtain ⟨p, hp, kp⟩ := (later_hush g i who).proposals q hq
    exact w.proposed p hp c (kp.mutation ▸ hc)

theorem waking_advanceFrom {skew : Nat} {m : Ident} {H S t : Nat} :
    ∀ (n now : Nat) (g : Group), Waking m H S t now g → pending g ≤ n →
      ∃ now', Waking m H S t now' (advanceFrom skew t n now g).1 ∧
        nextTick (advanceFrom skew t n now g).1 now' t = none := by
  intro n
  induction n with
  | zero =>
    intro now g w hn
    refine ⟨now, w, ?_⟩
    have hp : g.proposals = [] := List.length_eq_zero_iff.mp (by unfold pending at hn; omega)
    have hm : g.presentMembers = [] :=
      List.length_eq_zero_iff.mp (by unfold pending at hn; omega)
    show nextTick g now t = none
    simp [nextTick, silences, deadlines, hp, hm, earliest]
  | succ n ih =>
    intro now g w hn
    unfold advanceFrom
    split
    · rename_i h
      exact ⟨now, w, h⟩
    · rename_i i k h
      have := tick_pending (skew := skew) w.sound h
      exact ih i _ (waking_tick w h) (by omega)

/-- Run far enough, and everyone is silent, while `m` is still a member. -/
theorem wake {skew : Nat} {m : Ident} {H S t : Nat} {g : Group}
    (w : Waking m H S t g.last g) (hfar : H + S + 2 ≤ t) :
    let g' := (advance skew g t).1
    Sound g' ∧ m ∈ g'.members ∧ (∀ x ∈ g'.members, g'.here x = false) ∧
      ∀ p ∈ g'.proposals, p.due = none ∧ p.mutation ≠ .remove m := by
  obtain ⟨now', w', quiet⟩ :=
    waking_advanceFrom (skew := skew) _ _ _ w (fuel_enough w.member)
  obtain ⟨hs, _⟩ := nextTick_none quiet
  refine ⟨w'.sound, w'.member, fun x hx => ?_,
    fun p hp => ⟨(w'.idle p hp).2, w'.safe p hp⟩⟩
  cases h : (advance skew g t).1.here x with
  | false => rfl
  | true =>
    have h1 := w'.seen x hx
    have h2 := w'.silence
    have h3 := w'.now_le
    have : (max now' ((advance skew g t).1.seen x +
          (advance skew g t).1.config.silence + 1), x) ∈
        silences (advance skew g t).1 now' t := by
      refine mem_silences.mpr ⟨List.mem_filter.mpr ⟨hx, h⟩, rfl, ?_⟩
      unfold advance
      omega
    unfold advance at this
    rw [hs] at this; cases this

/-! ## Alone -/

/-- `m` is the only one present, has just signed at `t`, and nothing else is
    under way. -/
structure Calm (m : Ident) (t : Nat) (g : Group) : Prop where
  sound : Sound g
  member : m ∈ g.members
  alone : ∀ x ∈ g.members, g.here x = true → x = m
  here : g.here m = true
  seen : g.seen m = t
  last : g.last = t
  idle : ∀ p ∈ g.proposals, Idle m p

/-- While `m` alone is present, nothing happens by itself before `m` falls
    silent or a deadline comes. -/
theorem still {skew : Nat} {m : Ident} {t u : Nat} {g : Group} (hl : g.last = t)
    (alone : ∀ x ∈ g.members, g.here x = true → x = m) (seen : g.seen m = t)
    (hu : u ≤ t + g.config.silence)
    (dues : ∀ p ∈ g.proposals, ∀ d, p.due = some d → u < d) :
    advance skew g u = (g, []) := by
  refine advanceFrom_none ?_ _
  have hs : silences g g.last u = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, x⟩ h => ?_
    obtain ⟨hx, rfl, hle⟩ := mem_silences.mp h
    obtain ⟨hm, hh⟩ := List.mem_filter.mp hx
    have := alone x hm hh; subst this
    rw [seen] at hle; omega
  have hd : deadlines g g.last u = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, p⟩ h => ?_
    obtain ⟨hp, d, hd, rfl, hle⟩ := mem_deadlines.mp h
    have := dues p hp d hd
    omega
  simp [nextTick, hs, hd, earliest]

theorem calm_still {skew : Nat} {m : Ident} {t u : Nat} {g : Group}
    (c : Calm m t g) (hu : u ≤ t + g.config.silence) :
    advance skew g u = (g, []) :=
  still c.last c.alone c.seen hu fun p hp d hd => by
    rw [(c.idle p hp).due] at hd; cases hd

theorem cleanup_approvals {g : Group} (s : Sound g) {q : Proposal}
    (h : q ∈ (cleanup g).proposals) :
    ∃ p ∈ g.proposals, Kept p q ∧ ∀ x ∈ q.approvals, x ∈ g.members := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  refine ⟨p, (List.mem_filter.mp hp).1,
    ⟨rfl, rfl, rfl, rfl, fun x hx => (List.mem_filter.mp hx).1⟩, fun x hx => ?_⟩
  have := List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  dsimp only at this
  split at this
  · exact this
  · exact s.admins_members x this

/-- Cleaning up keeps a proposal that has its standing and whose approvals are
    all voters'. -/
theorem cleanup_split {g : Group} {A : List Proposal} {p : Proposal}
    (h : g.proposals = A ++ [p]) (hk : keeps g p = true)
    (hv : ∀ x ∈ p.approvals,
      x ∈ (if p.mutation.isElect then g.members else g.admins)) :
    ∃ A', (cleanup g).proposals = A' ++ [p] ∧
      ∀ q ∈ A', ∃ r ∈ A, Kept r q := by
  have same : p.approvals.filter
      (if p.mutation.isElect then g.members else g.admins).contains = p.approvals :=
    List.filter_eq_self.mpr fun x hx => List.contains_iff_mem.mpr (hv x hx)
  refine ⟨(A.filter (keeps g)).map fun r =>
    { r with approvals := r.approvals.filter fun x =>
        (if r.mutation.isElect then g.members else g.admins).contains x }, ?_, ?_⟩
  · simp only [cleanup, h, List.filter_append, List.map_append,
      List.filter_cons_of_pos hk, List.filter_nil, List.map_cons, List.map_nil, same]
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact ⟨r, (List.mem_filter.mp hr).1,
      ⟨rfl, rfl, rfl, rfl, fun x hx => (List.mem_filter.mp hx).1⟩⟩

theorem idle_kept {m : Ident} {p q : Proposal} (h : Idle m p) (k : Kept p q) : Idle m q where
  approvals := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    have := k.approvals x hx
    rw [h.approvals] at this; cases this
  due := k.due.trans h.due
  safe := k.mutation ▸ h.safe

/-- Judging when nothing can pass outright: the deadlines are all that move. -/
theorem judge_quiet {skew t : Nat} {g : Group}
    (h : ∀ p ∈ (cleanup g).proposals, passesFull (cleanup g) p = false) :
    (judge skew g t).1 =
      { cleanup g with proposals := (cleanup g).proposals.map (mark skew (cleanup g) t) } := by
  unfold judge
  rw [enactFull_none (acc := (cleanup g, [])) h]

theorem map_idle {m : Ident} {skew t : Nat} {g : Group} {A : List Proposal}
    (h : ∀ p ∈ A, Idle m p) : A.map (mark skew g t) = A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, mark_idle (h x (.head _)), ih fun p hp => h p (.tail _ hp)]

/-! ## The member's own actions, on the server -/

section
variable (C : Assumptions)

/-- A member can always submit what the group rules allow them: the action is
    admitted and the group takes exactly one step. -/
theorem own_action {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) (t : Nat) (payload : Payload)
    (hng : payload.isGenesis = false) (happ : ∀ d, payload ≠ .app d)
    (ht : (group C skew (s.chain gid)).last ≤ t)
    (hm : m ∈ (advance skew (group C skew (s.chain gid)) t).1.members)
    (hr : ∀ a : Action, a.signer = m → a.payload = payload →
      membershipOk skew (madeFor s gid)
        ((advance skew (group C skew (s.chain gid)) t).1.see m t) a = true) :
    ∃ (a : Action) (s' : State), a.signer = m ∧ a.gid = gid ∧ a.time = t ∧
      a.payload = payload ∧ admit C skew judge t s a = some s' ∧ Inv C skew s' ∧
      group C skew (s'.chain gid) =
        ((group C skew (s.chain gid)).step (idOf C) skew a).group ∧
      ∀ p ∈ (group C skew (s.chain gid)).proposals, p.id ≠ idOf C a := by
  have hm₀ := (aged_advance skew _ t).members m hm
  have hkel := hi.hosted C hm₀
  have hne := member_of_nonempty_chain C hm₀
  obtain ⟨e, he⟩ : ∃ e, (s.kel m).getLast? = some e :=
    ⟨_, List.getLast?_eq_some_getLast hkel⟩
  obtain ⟨z, hz⟩ : ∃ z, (s.chain gid).getLast? = some z :=
    ⟨_, List.getLast?_eq_some_getLast hne⟩
  obtain ⟨sig, hsig⟩ := hk gid (C.digest e) payload (head C (s.chain gid)) t
  let a : Action := ⟨m, gid, C.digest e, payload, head C (s.chain gid), t, sig⟩
  have adm : Admissible C skew judge t s a := by
    refine ⟨hsig, by simp [tip, a, he], rfl, fun h => ?_, ?_⟩
    · rw [show a.payload = payload from rfl, hng] at h; cases h
    · have hc : (advance skew (group C skew (s.chain gid)) t).1.members.contains m = true :=
        List.contains_iff_mem.mpr hm
      have happok : appOk judge (s.chain gid) a = true := by
        unfold appOk
        split
        · rename_i d hd; exact absurd hd (happ d)
        · rfl
      simp only [groupOk, fresh, a, hng, hc, Bool.false_or, Bool.and_true,
        hr a rfl rfl, decide_eq_true ht, Nat.le_refl, decide_true,
        decide_eq_true (Nat.le_add_right t skew), Bool.true_and]
      exact happok
  have self : (s.append a).chain gid = s.chain gid ++ [a] := by
    simp [State.append, a]
  refine ⟨a, s.append a, rfl, rfl, rfl, rfl, (admit_some C).mpr ⟨adm, rfl⟩,
    inv_admit C hi adm, by rw [self, group_append], fun p hp e' => ?_⟩
  obtain ⟨b, hb, eb⟩ := hi.ids gid p hp
  have : b = a := chain_digest_inj C _ _ (eb.symm.trans e')
  subst this
  have props := (Line.props (chain_digest_inj C) (hi.chain_line gid)).2.2 z hz _ hb
  exact props (by simp [a, head, hz])

/-- The first action after a long absence leaves `m` alone, with nothing under
    way. -/
theorem wake_up {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) {H S t : Nat}
    (w : Waking m H S t (group C skew (s.chain gid)).last (group C skew (s.chain gid)))
    (hfar : H + S + 2 ≤ t) :
    ∃ s', OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      Calm m t (group C skew (s'.chain gid)) ∧
      (group C skew (s'.chain gid)).config =
        (advance skew (group C skew (s.chain gid)) t).1.config := by
  obtain ⟨snd, hm, silent, props⟩ := wake (skew := skew) w hfar
  obtain ⟨a, s', hs, hg, htime, hpay, hadm, hi', hgroup, _⟩ :=
    own_action C hi hk gid t .present rfl (fun _ h => by cases h) w.now_le hm
      (judge := judge) fun a _ hp => by simp [membershipOk, hp]
  refine ⟨s', .step t a hs hg hadm (.refl _), hi', ?_⟩
  generalize hg₀ : group C skew (s.chain gid) = g at *
  generalize hg' : (advance skew g t).1 = g' at *
  have ready : g.ready skew a = cleanup (g'.see m t) := by
    unfold Group.ready
    rw [htime, hs, hg']
  have direct' : direct (idOf C a) (g.ready skew a) a = cleanup (g'.see m t) := by
    unfold direct; rw [hpay, ready]
  have s₁ : Sound (cleanup (g'.see m t)) :=
    ((later_see g' m t).trans (later_cleanup _)).sound snd
  have noApprovals : ∀ q ∈ (cleanup (cleanup (g'.see m t))).proposals,
      q.approvals = [] ∧ q.mutation ≠ .remove m := by
    intro q hq
    obtain ⟨p₁, hp₁, k₁, mem⟩ := cleanup_approvals s₁ hq
    obtain ⟨p, hp, k⟩ := (later_cleanup (g'.see m t)).proposals p₁ hp₁
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, ?_⟩
    · have h1 : g'.here x = true :=
        snd.approvals_here p hp x (k.approvals x (k₁.approvals x hx))
      rw [silent x (mem x hx)] at h1; cases h1
    · rw [k₁.mutation, k.mutation]; exact (props p hp).2
  have full : ∀ p ∈ (cleanup (cleanup (g'.see m t))).proposals,
      passesFull (cleanup (cleanup (g'.see m t))) p = false :=
    fun p hp => passesFull_none (noApprovals p hp).1
  have j := judge_quiet (skew := skew) (t := t) full
  have result : group C skew (s'.chain gid) =
      { (Sovereign.judge skew (cleanup (g'.see m t)) t).1 with last := t } := by
    rw [hgroup, step_group, direct', htime]
  have sound' := hi'.sound gid
  rw [result, j] at sound' ⊢
  refine ⟨⟨sound', hm, fun x hx h => ?_, ?_, ?_, rfl, fun q hq => ?_⟩, rfl⟩
  · rcases (see_here g' m x t).mp h with h | h
    · exact h
    · rw [silent x hx] at h; cases h
  · exact (see_here g' m m t).mpr (.inl rfl)
  · exact upd_same _ _ _
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have idle : ∀ r ∈ (cleanup (cleanup (g'.see m t))).proposals, r.due = none →
        Idle m r := fun r hr hd =>
      ⟨(noApprovals r hr).1, hd, (noApprovals r hr).2⟩
    exact
      { approvals := (noApprovals p hp).1
        due := by
          show (mark skew _ t p).due = none
          unfold mark
          rw [passesPresent_none (noApprovals p hp).1]; rfl
        safe := (noApprovals p hp).2 }

/-! ## A wait, carried to its end -/

/-- `m` alone is present, signed at `t`, and the one proposal with `m`'s
    approval waits until `d`. -/
structure Pending (m : Ident) (t d : Nat) (p : Proposal) (g : Group) : Prop where
  sound : Sound g
  member : m ∈ g.members
  alone : ∀ x ∈ g.members, g.here x = true → x = m
  here : g.here m = true
  seen : g.seen m = t
  last : g.last = t
  before : t < d
  split : ∃ A, g.proposals = A ++ [p] ∧ ∀ q ∈ A, Idle m q ∧ q.id ≠ p.id
  approvals : p.approvals = [m]
  due : p.due = some d
  voter : m ∈ (if p.mutation.isElect then g.members else g.admins)
  standing : keeps g p = true
  notFull : passesFull g p = false
  passes : passesPresent g p = true
  valid : p.mutation.validAt g = true
  safe : p.mutation ≠ .remove m

/-- What an enacted wait leaves behind. -/
structure Done (m : Ident) (t : Nat) (mu : Mutation) (g : Group) : Prop where
  effect : Effect g mu
  member : m ∈ g.members
  last : g.last = t
  calm : (∀ x, mu ≠ .grant x) → Calm m t g

/-- One sign of presence before the deadline keeps the wait going. -/
theorem keep_waiting {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) {t u d : Nat} {p : Proposal}
    (w : Pending m t d p (group C skew (s.chain gid))) (htu : t ≤ u)
    (hu : u ≤ t + (group C skew (s.chain gid)).config.silence) (hud : u < d) :
    ∃ s', OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      Pending m u d p (group C skew (s'.chain gid)) ∧
      (group C skew (s'.chain gid)).config = (group C skew (s.chain gid)).config := by
  obtain ⟨A, hA, idleA⟩ := w.split
  have calm : advance skew (group C skew (s.chain gid)) u =
      (group C skew (s.chain gid), []) := by
    refine still w.last w.alone w.seen hu fun q hq e he => ?_
    rw [hA] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [(idleA q hq).1.due] at he; cases he
    · simp at hq; subst hq
      rw [w.due] at he; cases he; exact hud
  obtain ⟨a, s', hs, hg, htime, hpay, hadm, hi', hgroup, _⟩ :=
    own_action C hi hk gid u .present rfl (fun _ h => by cases h)
      (by rw [w.last]; exact htu) (by rw [calm]; exact w.member)
      (judge := judge) fun a _ hp => by simp [membershipOk, hp]
  refine ⟨s', .step u a hs hg hadm (.refl _), hi', ?_⟩
  have sound' := hi'.sound gid
  generalize group C skew (s.chain gid) = g at *
  have ready : g.ready skew a = cleanup { g with seen := upd g.seen m u } := by
    unfold Group.ready
    rw [htime, hs, calm, see_again w.here]
  have direct' : direct (idOf C a) (g.ready skew a) a =
      cleanup { g with seen := upd g.seen m u } := by
    unfold direct; rw [hpay, ready]
  have voters : ∀ x ∈ p.approvals,
      x ∈ (if p.mutation.isElect then g.members else g.admins) := by
    rw [w.approvals]; intro x hx; simp at hx; subst hx; exact w.voter
  obtain ⟨A₁, hA₁, k₁⟩ := cleanup_split (g := { g with seen := upd g.seen m u })
    hA w.standing voters
  obtain ⟨A₂, hA₂, k₂⟩ := cleanup_split
    (g := cleanup { g with seen := upd g.seen m u }) hA₁ w.standing voters
  have idle₁ : ∀ q ∈ A₁, Idle m q ∧ q.id ≠ p.id := by
    intro q hq
    obtain ⟨r, hr, k⟩ := k₁ q hq
    exact ⟨idle_kept (idleA r hr).1 k, k.id ▸ (idleA r hr).2⟩
  have idle₂ : ∀ q ∈ A₂, Idle m q ∧ q.id ≠ p.id := by
    intro q hq
    obtain ⟨r, hr, k⟩ := k₂ q hq
    exact ⟨idle_kept (idle₁ r hr).1 k, k.id ▸ (idle₁ r hr).2⟩
  have full : ∀ q ∈ (cleanup (cleanup { g with seen := upd g.seen m u })).proposals,
      passesFull (cleanup (cleanup { g with seen := upd g.seen m u })) q = false := by
    intro q hq
    rw [hA₂] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact passesFull_none (idle₂ q hq).1.approvals
    · simp at hq; subst hq; exact w.notFull
  have j := judge_quiet (skew := skew) (t := u) full
  have marked : mark skew (cleanup (cleanup { g with seen := upd g.seen m u })) u p = p := by
    unfold mark
    rw [show passesPresent (cleanup (cleanup { g with seen := upd g.seen m u })) p = true
      from w.passes, w.due]
    cases p
    have := w.due
    simp only at this
    subst this
    rfl
  have result : group C skew (s'.chain gid) =
      { cleanup (cleanup { g with seen := upd g.seen m u }) with
        proposals := A₂ ++ [p], last := u } := by
    rw [hgroup, step_group, direct', htime, j, hA₂, List.map_append,
      map_idle fun q hq => (idle₂ q hq).1, List.map_cons, List.map_nil, marked]
  rw [result] at sound' ⊢
  exact ⟨⟨sound', w.member, w.alone, w.here, upd_same _ _ _, rfl, hud,
    ⟨A₂, rfl, idle₂⟩, w.approvals, w.due, w.voter, w.standing, w.notFull,
    w.passes, by rw [← w.valid]; cases p.mutation <;> rfl, w.safe⟩, rfl⟩

/-- The sign of presence that reaches the deadline enacts the proposal. -/
theorem end_wait {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) {t d : Nat} {p : Proposal}
    (w : Pending m t d p (group C skew (s.chain gid)))
    (hd : d ≤ t + (group C skew (s.chain gid)).config.silence) :
    ∃ s', OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      Done m d p.mutation (group C skew (s'.chain gid)) := by
  obtain ⟨A, hA, idleA⟩ := w.split
  have htd : t ≤ d := Nat.le_of_lt w.before
  generalize hg₀ : group C skew (s.chain gid) = g at *
  have hpm : p ∈ g.proposals := by rw [hA]; simp
  have first : nextTick g g.last d = some (d, .deadline p) := by
    have hs : silences g g.last d = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, x⟩ h => ?_
      obtain ⟨hx, rfl, hle⟩ := mem_silences.mp h
      obtain ⟨hm, hh⟩ := List.mem_filter.mp hx
      have := w.alone x hm hh; subst this
      rw [w.seen] at hle; omega
    have hdl : deadlines g g.last d = [(d, p)] := by
      have none : ∀ (l : List Proposal), (∀ q ∈ l, q.due = none) →
          (l.filterMap fun q => q.due.bind fun e =>
            if max g.last e ≤ d then some (max g.last e, q) else Option.none) = [] := by
        intro l h
        refine List.filterMap_eq_nil_iff.mpr fun q hq => ?_
        rw [h q hq]; rfl
      have hmax : max g.last d = d := by rw [w.last]; omega
      unfold deadlines
      rw [hA, List.filterMap_append, none A fun q hq => (idleA q hq).1.due]
      simp [w.due, hmax]
    simp [nextTick, hs, hdl, earliest]
  generalize hr : (enact g d p).1 = r
  have later : Later g r := hr ▸ later_enact hpm
  have rsound : Sound r := later.sound w.sound
  have rmember : m ∈ r.members := hr ▸ enact_member w.member w.safe
  have rprops : ∀ q ∈ r.proposals, Idle m q := by
    intro q hq
    have hq' : q ∈ A := by
      rw [← hr, enact_valid w.valid] at hq
      obtain ⟨q₁, hq₁, k₁⟩ := (later_lapse _ d).proposals q hq
      obtain ⟨q₂, hq₂, k₂⟩ := (later_cleanup _).proposals q₁ hq₁
      rw [apply_proposals] at hq₂
      obtain ⟨hmem, hid⟩ := List.mem_filter.mp hq₂
      rw [hA] at hmem
      rcases List.mem_append.mp hmem with h | h
      · have k := k₂.trans k₁
        have e : q = q₂ := by
          have h0 := (idleA q₂ h).1.approvals
          have h1 : q.approvals = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
            have := k.approvals x hx
            rw [h0] at this; cases this
          cases q; cases q₂
          have := k.id; have := k.proposer; have := k.mutation; have := k.due
          simp_all
        exact e ▸ h
      · simp at h; subst h; simp at hid
    exact (idleA q hq').1
  have rpresent : ∀ x ∈ r.presentMembers, d ≤ r.seen x + r.config.silence := by
    intro x hx
    rw [← hr, enact_valid w.valid] at hx ⊢
    exact lapse_present hx
  have noMore : ∀ n acc, acc.1 = r → enactFull d n acc = acc := by
    intro n acc e
    refine enactFull_none fun q hq => ?_
    exact passesFull_none (rprops q (e ▸ hq)).approvals
  have quiet : nextTick r d d = none := by
    have hs : silences r d d = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, x⟩ h => ?_
      obtain ⟨hx, rfl, hle⟩ := mem_silences.mp h
      have := rpresent x hx
      omega
    have hdl : deadlines r d d = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, q⟩ h => ?_
      obtain ⟨hq, e, he, _⟩ := mem_deadlines.mp h
      rw [(rprops q hq).due] at he; cases he
    simp [nextTick, hs, hdl, earliest]
  have advanced : (advance skew g d).1 = r := by
    have fuel : ∃ n, (g.proposals.length + 1) * (g.members.length + 1) = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).symm⟩
    obtain ⟨n, hn⟩ := fuel
    have tickd : (tick skew g d (.deadline p)).1 = r := by
      have settled : (settle g d (.deadline p)).1 = r := by
        show (enactFull d (enact g d p).1.proposals.length (enact g d p)).1 = r
        rw [noMore _ _ hr, hr]
      show start skew (settle g d (.deadline p)).1 d = r
      rw [settled]
      exact start_eq_self fun q hq _ => passesPresent_none (rprops q hq).approvals
    unfold advance
    rw [hn]
    simp only [advanceFrom, first, tickd, advanceFrom_none quiet]
  obtain ⟨a, s', hs, hg, htime, hpay, hadm, hi', hgroup, _⟩ :=
    own_action C hi hk gid d .present rfl (fun _ h => by cases h)
      (by rw [hg₀, w.last]; exact htd) (by rw [hg₀, advanced]; exact rmember)
      (judge := judge) fun a _ hp => by simp [membershipOk, hp]
  refine ⟨s', .step d a hs hg hadm (.refl _), hi', ?_⟩
  have sound' := hi'.sound gid
  rw [hg₀] at hgroup
  have ready : g.ready skew a = cleanup (r.see m d) := by
    unfold Group.ready
    rw [htime, hs, advanced]
  have direct' : direct (idOf C a) (g.ready skew a) a = cleanup (r.see m d) := by
    unfold direct; rw [hpay, ready]
  have idle : ∀ q ∈ (cleanup (cleanup (r.see m d))).proposals, Idle m q := by
    intro q hq
    obtain ⟨q₁, hq₁, k₁⟩ := (later_cleanup _).proposals q hq
    obtain ⟨q₂, hq₂, k₂⟩ := (later_cleanup (r.see m d)).proposals q₁ hq₁
    exact idle_kept (rprops q₂ hq₂) (k₂.trans k₁)
  have j := judge_quiet (skew := skew) (t := d) (g := cleanup (r.see m d))
    fun q hq => passesFull_none (idle q hq).approvals
  have result : group C skew (s'.chain gid) =
      { cleanup (cleanup (r.see m d)) with last := d } := by
    rw [hgroup, step_group, direct', htime, j, map_idle idle]
  rw [result] at sound' ⊢
  have eff : Effect r p.mutation := hr ▸ effect_enact w.valid
  refine ⟨effect_congr rfl rfl rfl rfl eff, rmember, rfl, fun nogrant => ?_⟩
  refine ⟨sound', rmember, fun x hx h => ?_, (see_here r m m d).mpr (.inl rfl),
    upd_same _ _ _, rfl, idle⟩
  rcases (see_here r m x d).mp h with h | h
  · exact h
  · -- only a grant makes anyone else present
    have hxg : x ∈ g.members := later.members x hx
    have was : g.here x = true := by
      rw [← hr, enact_valid w.valid] at h
      unfold lapse at h
      rw [hush_here, Bool.and_eq_true] at h
      have h1 := h.1
      cases hmu : p.mutation with
      | grant y => exact absurd hmu (nogrant y)
      | elect y =>
        rw [hmu] at h1
        have : y = m := by
          have v := w.valid
          rw [hmu] at v
          simp [Mutation.validAt] at v
          exact w.alone y v.1.1.1.1 v.1.1.2
        subst this
        rcases (see_here _ y x d).mp h1 with e | e
        · rw [e]; exact w.here
        · exact e
      | remove y => rw [hmu] at h1; exact h1
      | revoke y => rw [hmu] at h1; exact h1
      | configure c => rw [hmu] at h1; exact h1
      | move a => rw [hmu] at h1; exact h1
    exact w.alone x hxg was

/-- Signing often enough, `m` carries a wait to its end. -/
theorem carry {skew : Nat} {judge : Judge} {m : Ident} (hk : KeyWorks C m)
    (gid : GroupId) {d : Nat} {p : Proposal} :
    ∀ (k : Nat) (s : State) (t : Nat), d - t ≤ k → Inv C skew s →
      Pending m t d p (group C skew (s.chain gid)) →
      ∃ s', OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
        Done m d p.mutation (group C skew (s'.chain gid)) := by
  intro k
  induction k with
  | zero => intro s t hk' _ w; have := w.before; omega
  | succ k ih =>
    intro s t hk' hi w
    have pos : 0 < (group C skew (s.chain gid)).config.silence :=
      (w.sound.timed (List.ne_nil_of_mem w.member)).1
    by_cases h : d ≤ t + (group C skew (s.chain gid)).config.silence
    · exact end_wait C hi hk gid w h
    · obtain ⟨s', run, hi', w', _⟩ :=
        keep_waiting C (judge := judge) hi hk gid
          (u := t + (group C skew (s.chain gid)).config.silence) w
          (Nat.le_add_right _ _) (Nat.le_refl _) (by omega)
      obtain ⟨s'', run', hi'', done⟩ :=
        ih s' _ (by have := w.before; omega) hi' w'
      exact ⟨s'', run.trans run', hi'', done⟩

/-! ## Proposing and approving alone -/

/-- From calm, `m` proposes a change and approves it. It is enacted at once
    when `m` is the only admin, and otherwise when the wait ends, which `m`
    reaches by signing. -/
theorem enact_alone {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) {t : Nat}
    (c : Calm m t (group C skew (s.chain gid))) (mu : Mutation)
    (hstand : if mu.isElect then m ∉ (group C skew (s.chain gid)).admins
      else m ∈ (group C skew (s.chain gid)).admins)
    (hconf : mu.configOk skew = true)
    (hvalid : mu.validAt (group C skew (s.chain gid)) = true)
    (hsafe : mu ≠ .remove m)
    (hown : mu = .revoke m → (group C skew (s.chain gid)).admins.length < 3) :
    ∃ s' u, OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      u ≤ t + skew + (group C skew (s.chain gid)).config.wait ∧ t ≤ u ∧
      Done m u mu (group C skew (s'.chain gid)) := by
  -- the proposal
  have calm₀ := calm_still (skew := skew) (u := t) c (Nat.le_add_right _ _)
  have hr₁ : ∀ a : Action, a.signer = m → a.payload = .propose mu →
      membershipOk skew (madeFor s gid)
        ((advance skew (group C skew (s.chain gid)) t).1.see m t) a = true := by
    intro a hs hp
    rw [calm₀, see_again c.here]
    have v : mu.validAt { group C skew (s.chain gid) with
        seen := upd (group C skew (s.chain gid)).seen m t } = true := by
      rw [← hvalid]; cases mu <;> rfl
    simp only [membershipOk, hp, hs, hconf, v, Bool.and_true]
    cases he : mu.isElect
    · rw [he] at hstand; simpa [he] using hstand
    · rfl
  obtain ⟨a, s₁, hs₁, hg₁, htime₁, hpay₁, hadm₁, hi₁, hgroup₁, fresh₁⟩ :=
    own_action C hi hk gid t (.propose mu) rfl (fun _ h => by cases h)
      (by rw [c.last]; exact Nat.le_refl _) (by rw [calm₀]; exact c.member)
      (judge := judge) hr₁
  generalize hg₀ : group C skew (s.chain gid) = g at *
  let p₀ : Proposal := ⟨idOf C a, m, mu, [], Option.none⟩
  let g₁ : Group := { g with seen := upd g.seen m t }
  have hready : g.ready skew a = cleanup g₁ := by
    unfold Group.ready
    rw [htime₁, hs₁, calm₀, see_again c.here]
  have noAdmins : mu.isElect = true → g.presentAdmins = [] := by
    intro he
    rw [he] at hstand
    refine List.filter_eq_nil_iff.mpr fun x hx h => ?_
    have := c.alone x (c.sound.admins_members x hx) h
    subst this; exact hstand hx
  have standing : ∀ h : Group, h.members = g.members → h.admins = g.admins →
      h.here = g.here → ∀ q : Proposal, q.proposer = m → q.mutation = mu →
      keeps h q = true := by
    intro h hm ha hh q hq hmu
    unfold keeps Group.presentAdmins
    rw [hq, hmu, hm, ha, hh]
    cases he : mu.isElect
    · rw [he] at hstand
      simpa using hstand
    · have := noAdmins he
      unfold Group.presentAdmins at this
      simp [this, c.member]
  have voter : m ∈ (if mu.isElect then g.members else g.admins) := by
    cases he : mu.isElect
    · rw [he] at hstand; simpa using hstand
    · exact c.member
  -- after the proposal: the idle ones, then `m`'s own
  have hdir₁ : (direct (idOf C a) (g.ready skew a) a).proposals =
      (cleanup g₁).proposals ++ [p₀] := by
    unfold direct
    rw [hpay₁, hready, hs₁]
  generalize hd₁ : direct (idOf C a) (g.ready skew a) a = e₁ at *
  have e₁m : e₁.members = g.members ∧ e₁.admins = g.admins ∧ e₁.here = g.here ∧
      e₁.config = g.config ∧ e₁.seen = upd g.seen m t := by
    rw [← hd₁]; unfold direct; rw [hpay₁, hready]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have e₁p : e₁.place = g.place := by
    rw [← hd₁]; unfold direct; rw [hpay₁, hready]; rfl
  obtain ⟨A, hA, kA⟩ := cleanup_split (g := e₁) hdir₁
    (standing e₁ e₁m.1 e₁m.2.1 e₁m.2.2.1 p₀ rfl rfl) (fun x hx => by cases hx)
  have oldIds : ∀ q ∈ (cleanup g₁).proposals, Idle m q ∧ q.id ≠ p₀.id := by
    intro q hq
    obtain ⟨r, hr, k⟩ := (later_cleanup g₁).proposals q hq
    exact ⟨idle_kept (c.idle r hr) k, by rw [k.id]; exact fresh₁ r hr⟩
  have idleA : ∀ q ∈ A, Idle m q ∧ q.id ≠ p₀.id := by
    intro q hq
    obtain ⟨r, hr, k⟩ := kA q hq
    exact ⟨idle_kept (oldIds r hr).1 k, by rw [k.id]; exact (oldIds r hr).2⟩
  have full₁ : ∀ q ∈ (cleanup e₁).proposals, passesFull (cleanup e₁) q = false := by
    intro q hq
    rw [hA] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact passesFull_none (idleA q hq).1.approvals
    · simp at hq; subst hq; exact passesFull_none rfl
  have mark₁ : mark skew (cleanup e₁) t p₀ = p₀ := by
    unfold mark
    rw [passesPresent_none (p := p₀) rfl]
    rfl
  have result₁ : group C skew (s₁.chain gid) =
      { cleanup e₁ with proposals := A ++ [p₀], last := t } := by
    rw [hgroup₁, step_group, hd₁, htime₁, judge_quiet full₁, hA, List.map_append,
      map_idle fun q hq => (idleA q hq).1, List.map_cons, List.map_nil, mark₁]
  have sound₁ := hi₁.sound gid
  generalize hg₂ : group C skew (s₁.chain gid) = h at *
  have hm' : h.members = g.members := by rw [result₁]; exact e₁m.1
  have ha' : h.admins = g.admins := by rw [result₁]; exact e₁m.2.1
  have hh' : h.here = g.here := by rw [result₁]; exact e₁m.2.2.1
  have hc' : h.config = g.config := by rw [result₁]; exact e₁m.2.2.2.1
  have hpl' : h.place = g.place := by rw [result₁]; exact e₁p
  have hs' : h.seen = upd g.seen m t := by rw [result₁]; exact e₁m.2.2.2.2
  have hl' : h.last = t := by rw [result₁]
  have hp' : h.proposals = A ++ [p₀] := by rw [result₁]
  have calm₁ : advance skew h t = (h, []) := by
    refine still (m := m) hl' (fun x hx hxh => ?_) (by rw [hs']; exact upd_same _ _ _)
      (Nat.le_add_right _ _) fun q hq e he => ?_
    · exact c.alone x (hm' ▸ hx) (by rw [hh'] at hxh; exact hxh)
    · rw [hp'] at hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [(idleA q hq).1.due] at he; cases he
      · simp at hq; subst hq; cases he
  have hereh : h.here m = true := by rw [hh']; exact c.here
  -- the approval
  have onlyM : g.members.filter g.here = [m] :=
    filter_only c.sound.members_nodup c.member c.here c.alone
  have hr₂ : ∀ b : Action, b.signer = m → b.payload = .approve p₀.id →
      membershipOk skew (madeFor s₁ gid) ((advance skew h t).1.see m t) b = true := by
    intro b hbs hbp
    rw [calm₁, see_again hereh]
    have found : (A ++ [p₀]).find? (·.id == p₀.id) = some p₀ := by
      rw [List.find?_append, List.find?_eq_none.mpr fun q hq => by
        simpa using (idleA q hq).2]
      simp
    simp only [membershipOk, hbp, hbs, hp', found]
    show (!([] : List Ident).contains m && _) = true
    simp only [List.contains_nil, Bool.not_false, Bool.true_and]
    cases he : mu.isElect
    · rw [he] at hstand
      have only : g.admins.filter g.here = [m] :=
        filter_only c.sound.admins_nodup (by simpa using hstand) c.here
          fun x hx => c.alone x (c.sound.admins_members x hx)
      simp only [p₀, Bool.false_eq_true, if_false, Group.presentAdmins, ha', hh',
        only]
      simpa using hstand
    · have none := noAdmins he
      unfold Group.presentAdmins at none
      simp only [p₀, if_true, Group.presentAdmins, Group.presentMembers, ha', hm',
        hh', none, onlyM]
      simp
  obtain ⟨b, s₂, hs₂, hg₂', htime₂, hpay₂, hadm₂, hi₂, hgroup₂, _⟩ :=
    own_action C hi₁ hk gid t (.approve p₀.id) rfl (fun _ h => by cases h)
      (by rw [hg₂, hl']; exact Nat.le_refl _)
      (by rw [hg₂, calm₁]; show m ∈ h.members; rw [hm']; exact c.member)
      (judge := judge) (by rw [hg₂]; exact hr₂)
  have run : OwnRun C skew judge m gid s s₂ :=
    .step t a hs₁ hg₁ hadm₁ (.step t b hs₂ hg₂' hadm₂ (.refl _))
  rw [hg₂] at hgroup₂
  let p₁ : Proposal := ⟨idOf C a, m, mu, [m], Option.none⟩
  let h₁ : Group := { h with seen := upd h.seen m t }
  have hready₂ : h.ready skew b = cleanup h₁ := by
    unfold Group.ready
    rw [htime₂, hs₂, calm₁, see_again hereh]
  obtain ⟨B, hB, kB⟩ := cleanup_split (g := h₁) (A := A) (p := p₀) hp'
    (standing h₁ hm' ha' hh' p₀ rfl rfl) (fun x hx => by cases hx)
  have idleB : ∀ q ∈ B, Idle m q ∧ q.id ≠ p₀.id := by
    intro q hq
    obtain ⟨r, hr, k⟩ := kB q hq
    exact ⟨idle_kept (idleA r hr).1 k, by rw [k.id]; exact (idleA r hr).2⟩
  have hdir₂ : (direct (idOf C b) (h.ready skew b) b).proposals = B ++ [p₁] := by
    unfold direct
    rw [hpay₂, hready₂, hs₂]
    show (cleanup h₁).proposals.map _ = _
    rw [hB, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · rw [List.map_congr_left (g := id) fun q hq => by
        simp [(idleB q hq).2], List.map_id]
    · simp [p₀, p₁]
  generalize hd₂ : direct (idOf C b) (h.ready skew b) b = e₂ at *
  have e₂m : e₂.members = g.members ∧ e₂.admins = g.admins ∧ e₂.here = g.here ∧
      e₂.config = g.config ∧ e₂.seen m = t := by
    rw [← hd₂]; unfold direct; rw [hpay₂, hready₂]
    exact ⟨hm', ha', hh', hc', upd_same _ _ _⟩
  have e₂p : e₂.place = g.place := by
    rw [← hd₂]; unfold direct; rw [hpay₂, hready₂]; exact hpl'
  have voters₁ : ∀ x ∈ p₁.approvals,
      x ∈ (if p₁.mutation.isElect then e₂.members else e₂.admins) := by
    intro x hx
    simp [p₁] at hx; subst hx
    rw [e₂m.1, e₂m.2.1]; exact voter
  have stand₂ := standing e₂ e₂m.1 e₂m.2.1 e₂m.2.2.1 p₁ rfl rfl
  obtain ⟨D, hD, kD⟩ := cleanup_split (g := e₂) hdir₂ stand₂ voters₁
  have idleD : ∀ q ∈ D, Idle m q ∧ q.id ≠ p₁.id := by
    intro q hq
    obtain ⟨r, hr, k⟩ := kD q hq
    exact ⟨idle_kept (idleB r hr).1 k, by rw [k.id]; exact (idleB r hr).2⟩
  have valid₂ : mu.validAt (cleanup e₂) = true := by
    have same : ∀ x y : Group, x.members = y.members → x.admins = y.admins →
        x.here = y.here → x.place = y.place → x.config = y.config →
          mu.validAt x = mu.validAt y := by
      intro x y hm ha hh hp hc
      cases mu <;>
        simp [Mutation.validAt, Mutation.apply, Group.presentAdmins, Group.roster,
          Group.see, hm, ha, hh, hp, hc]
    rw [same (cleanup e₂) g e₂m.1 e₂m.2.1 e₂m.2.2.1 e₂p e₂m.2.2.2.1]; exact hvalid
  have result₂ : group C skew (s₂.chain gid) =
      { (Sovereign.judge skew e₂ t).1 with last := t } := by
    rw [hgroup₂, step_group, hd₂, htime₂]
  by_cases hfull : passesFull (cleanup e₂) p₁ = true
  · -- `m` is the only admin: enacted at once
    have found : (cleanup e₂).proposals.find? (passesFull (cleanup e₂)) = some p₁ := by
      rw [hD, List.find?_append, List.find?_eq_none.mpr fun q hq => by
        simp [passesFull_none (idleD q hq).1.approvals]]
      simp [hfull]
    generalize hr : (enact (cleanup e₂) t p₁).1 = r at *
    have hpm : p₁ ∈ (cleanup e₂).proposals := by rw [hD]; simp
    have later : Later (cleanup e₂) r := hr ▸ later_enact hpm
    have rmember : m ∈ r.members := by
      rw [← hr]
      exact enact_member (by show m ∈ e₂.members; rw [e₂m.1]; exact c.member) hsafe
    have rprops : ∀ q ∈ r.proposals, Idle m q := by
      intro q hq
      rw [← hr, enact_valid (p := p₁) valid₂] at hq
      obtain ⟨q₁, hq₁, k₁⟩ := (later_lapse _ t).proposals q hq
      obtain ⟨q₂, hq₂, k₂⟩ := (later_cleanup _).proposals q₁ hq₁
      rw [apply_proposals] at hq₂
      obtain ⟨hmem, hid⟩ := List.mem_filter.mp hq₂
      rw [hD] at hmem
      rcases List.mem_append.mp hmem with h' | h'
      · exact idle_kept (idleD q₂ h').1 (k₂.trans k₁)
      · simp at h'; subst h'; simp at hid
    have enacted : (Sovereign.judge skew e₂ t).1 =
        { r with proposals := r.proposals.map (mark skew r t) } := by
      have len : ∃ n, e₂.proposals.length = n + 1 := ⟨B.length, by rw [hdir₂]; simp⟩
      obtain ⟨n, hn⟩ := len
      have step : (enactFull t e₂.proposals.length (cleanup e₂, [])).1 = r := by
        rw [hn]
        unfold enactFull
        simp only [found]
        rw [enactFull_none fun q hq => passesFull_none
          (rprops q (by rw [← hr]; exact hq)).approvals]
        exact hr
      unfold Sovereign.judge
      simp only [step]
    have result : group C skew (s₂.chain gid) = { r with last := t } := by
      rw [result₂, enacted, map_idle rprops]
    have sound₂ := hi₂.sound gid
    rw [result] at sound₂
    refine ⟨s₂, t, run, hi₂, by omega, Nat.le_refl _, ?_⟩
    rw [result]
    have eff : Effect r mu := hr ▸ effect_enact (p := p₁) valid₂
    refine ⟨effect_congr rfl rfl rfl rfl eff, rmember, rfl, fun nogrant => ?_⟩
    have notElect : mu.isElect = false := by
      cases he : mu.isElect with
      | false => rfl
      | true => unfold passesFull at hfull; simp [p₁, he] at hfull
    have seenr : r.seen m = t := by
      rcases hr ▸ enact_seen (cleanup e₂) t p₁ m with e | e
      · exact e.trans e₂m.2.2.2.2
      · exact e
    have here_r : ∀ x, r.here x = true → g.here x = true := by
      intro x hx
      rw [← hr, enact_valid (p := p₁) valid₂] at hx
      unfold lapse at hx
      rw [hush_here, Bool.and_eq_true] at hx
      have h1 := hx.1
      rw [← e₂m.2.2.1]
      cases hmu : mu with
      | grant y => exact absurd hmu (nogrant y)
      | elect y => rw [hmu] at notElect; cases notElect
      | remove y => simp only [p₁, hmu] at h1; exact h1
      | revoke y => simp only [p₁, hmu] at h1; exact h1
      | configure cf => simp only [p₁, hmu] at h1; exact h1
      | move a => simp only [p₁, hmu] at h1; exact h1
    have still_here : r.here m = true := by
      rw [← hr, enact_valid (p := p₁) valid₂]
      have base : ∀ h : Group, h.here m = true → h.seen m = t →
          (lapse h t).1.here m = true := by
        intro k hk1 hk2
        unfold lapse
        rw [hush_here, hk1, Bool.true_and, Bool.not_eq_true']
        cases hc : (k.presentMembers.filter
          fun y => decide (k.seen y + k.config.silence < t)).contains m with
        | false => rfl
        | true =>
          have := (List.mem_filter.mp (List.contains_iff_mem.mp hc)).2
          simp [hk2] at this
          omega
      have here₂ : e₂.here m = true := by rw [e₂m.2.2.1]; exact c.here
      cases hmu : mu with
      | grant y => exact absurd hmu (nogrant y)
      | elect y => rw [hmu] at notElect; cases notElect
      | remove y => simp only [p₁, hmu]; exact base _ here₂ e₂m.2.2.2.2
      | revoke y => simp only [p₁, hmu]; exact base _ here₂ e₂m.2.2.2.2
      | configure cf => simp only [p₁, hmu]; exact base _ here₂ e₂m.2.2.2.2
      | move a => simp only [p₁, hmu]; exact base _ here₂ e₂m.2.2.2.2
    refine ⟨sound₂, rmember, fun x hx h' => ?_, still_here, seenr, rfl, rprops⟩
    have hxg : x ∈ g.members := by
      have := later.members x hx
      exact e₂m.1 ▸ this
    exact c.alone x hxg (here_r x h')
  · -- it waits
    have notFull : passesFull (cleanup e₂) p₁ = false := by simpa using hfull
    have passes : passesPresent (cleanup e₂) p₁ = true := by
      unfold passesPresent reaches
      have m1 : majority 1 ≤ 1 := by decide
      cases he : mu.isElect
      · rw [he] at hstand
        have only : g.admins.filter g.here = [m] :=
          filter_only c.sound.admins_nodup (by simpa using hstand) c.here
            fun x hx => c.alone x (c.sound.admins_members x hx)
        have : (cleanup e₂).presentAdmins = [m] := by
          show e₂.admins.filter e₂.here = [m]
          rw [e₂m.2.1, e₂m.2.2.1]; exact only
        have say : (cleanup e₂).withSay mu [m] = [m] := by
          have same : (cleanup e₂).admins = g.admins := e₂m.2.1
          cases hm : mu with
          | remove x =>
            have : m ≠ x := fun e => hsafe (by rw [hm, e])
            simp [Group.withSay, this]
          | revoke x =>
            by_cases e : m = x
            · subst e
              have := hown hm
              simp [Group.withSay, same, Nat.not_le.mpr this]
            · simp [Group.withSay, e]
          | grant x => rfl
          | configure c => rfl
          | move a => rfl
          | elect x => rfl
        simp [p₁, this, say, counted, majority]
      · have none := noAdmins he
        have pa : (cleanup e₂).presentAdmins = [] := by
          show e₂.admins.filter e₂.here = []
          rw [e₂m.2.1, e₂m.2.2.1]; exact none
        have pm : (cleanup e₂).presentMembers = [m] := by
          show e₂.members.filter e₂.here = [m]
          rw [e₂m.1, e₂m.2.2.1]; exact onlyM
        simp [p₁, pa, pm, counted, majority]
    let d := t + skew + g.config.wait
    let p₂ : Proposal := ⟨idOf C a, m, mu, [m], some d⟩
    have full₂ : ∀ q ∈ (cleanup e₂).proposals, passesFull (cleanup e₂) q = false := by
      intro q hq
      rw [hD] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact passesFull_none (idleD q hq).1.approvals
      · simp at hq; subst hq; exact notFull
    have mark₂ : mark skew (cleanup e₂) t p₁ = p₂ := by
      unfold mark
      rw [passes]
      show { p₁ with due := some (t + skew + e₂.config.wait) } = p₂
      rw [e₂m.2.2.2.1]
    have result : group C skew (s₂.chain gid) =
        { cleanup e₂ with proposals := D ++ [p₂], last := t } := by
      rw [result₂, judge_quiet full₂, hD, List.map_append,
        map_idle fun q hq => (idleD q hq).1, List.map_cons, List.map_nil, mark₂]
    have sound₂ := hi₂.sound gid
    rw [result] at sound₂
    have hpos : t < d := by
      have := (c.sound.timed (List.ne_nil_of_mem c.member)).2
      simp only [d]; omega
    have pend : Pending m t d p₂ (group C skew (s₂.chain gid)) := by
      rw [result]
      refine ⟨sound₂, by show m ∈ e₂.members; rw [e₂m.1]; exact c.member,
        fun x hx hxh => ?_, by show e₂.here m = true; rw [e₂m.2.2.1]; exact c.here,
        e₂m.2.2.2.2, rfl, hpos, ⟨D, rfl, idleD⟩, rfl, rfl,
        by show m ∈ (if mu.isElect then e₂.members else e₂.admins)
           rw [e₂m.1, e₂m.2.1]; exact voter,
        standing _ e₂m.1 e₂m.2.1 e₂m.2.2.1 p₂ rfl rfl, notFull, passes, ?_, hsafe⟩
      · refine c.alone x (e₂m.1 ▸ hx) ?_
        have : e₂.here x = true := hxh
        rw [e₂m.2.2.1] at this; exact this
      · show mu.validAt { cleanup e₂ with proposals := D ++ [p₂], last := t } = true
        rw [← valid₂]; cases mu <;> rfl
    obtain ⟨s₃, run', hi₃, done⟩ :=
      carry C (judge := judge) hk gid (d - t) s₂ t (Nat.le_refl _) hi₂ pend
    exact ⟨s₃, d, run.trans run', hi₃, Nat.le_refl _, Nat.le_of_lt hpos, done⟩

/-! ## Never stalls -/

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The latest instant a group has recorded: its time, a deadline or a sign of
    presence. -/
def latest (g : Group) : Nat :=
  max g.last (max ((g.proposals.map fun p => p.due.getD 0).foldr max 0)
    ((g.members.map g.seen).foldr max 0))

/-- The longest of a setting, in force or proposed. -/
def longest (f : Config → Nat) (g : Group) : Nat :=
  max (f g.config) ((g.proposals.map fun p =>
    match p.mutation with
    | .configure c => f c
    | _ => 0).foldr max 0)

theorem longest_config {f : Config → Nat} {g g' : Group} (h : Aged g g') :
    f g'.config ≤ longest f g := by
  rcases h.config with e | ⟨p, hp, e⟩
  · rw [e]; exact Nat.le_max_left _ _
  · refine Nat.le_trans (le_foldr_max ?_) (Nat.le_max_right _ _)
    exact List.mem_map.mpr ⟨p, hp, by rw [e]⟩

theorem foldr_max_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    exact Nat.max_le.mpr ⟨h y (.head _), ih fun x hx => h x (.tail _ hx)⟩

/-- A later group has no longer period, in force or proposed. -/
theorem longest_aged {f : Config → Nat} {g g' : Group} (h : Aged g g') :
    longest f g' ≤ longest f g := by
  refine Nat.max_le.mpr ⟨longest_config h, foldr_max_le fun x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨p, hp, kp, _⟩ := h.proposals q hq
  have e : q.mutation = p.mutation := kp.mutation
  refine Nat.le_trans (le_foldr_max ?_) (Nat.le_max_right _ _)
  exact List.mem_map.mpr ⟨p, hp, by rw [e]⟩

/-- Every recorded group keeps only the approvals that can count. -/
theorem cleaned_group (skew : Nat) (chain : List Action) :
    Cleaned (group C skew chain) := by
  rcases List.eq_nil_or_concat chain with rfl | ⟨c, a, rfl⟩
  · intro p hp; cases hp
  rw [List.concat_eq_append, group_append, step_group]
  intro q hq x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact cleaned_enactFull a.time _ (cleanup _, []) (cleaned_cleanup _) p hp x hx

/-- The first action after a long absence leaves no approval and no wait. -/
theorem fade_up {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) {H S t : Nat}
    (w : Fading m H S t (group C skew (s.chain gid)).last (group C skew (s.chain gid)))
    (hfar : H + S + 2 ≤ t) :
    ∃ s', OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      Waking m t S (t + S + 2) (group C skew (s'.chain gid)).last
        (group C skew (s'.chain gid)) ∧
      longest (·.wait) (group C skew (s'.chain gid)) ≤
        longest (·.wait) (group C skew (s.chain gid)) := by
  obtain ⟨now', w', none⟩ := fade (skew := skew) w hfar
  obtain ⟨a, s', hs, hg, htime, hpay, hadm, hi', hgroup, _⟩ :=
    own_action C hi hk gid t .present rfl (fun _ h => by cases h)
      w.now_le w'.member
      (judge := judge) fun a _ hp => by simp [membershipOk, hp]
  refine ⟨s', .step t a hs hg hadm (.refl _), hi', ?_⟩
  have aged := aged_advance skew (group C skew (s.chain gid)) t
  generalize hg₀ : group C skew (s.chain gid) = g at *
  generalize hg' : (advance skew g t).1 = g' at *
  have ready : g.ready skew a = cleanup (g'.see m t) := by
    unfold Group.ready
    rw [htime, hs, hg']
  have direct' : direct (idOf C a) (g.ready skew a) a = cleanup (g'.see m t) := by
    unfold direct; rw [hpay, ready]
  have noApprovals : ∀ q ∈ (cleanup (cleanup (g'.see m t))).proposals,
      q.approvals = [] ∧ ∃ p ∈ g'.proposals, q.mutation = p.mutation := by
    intro q hq
    obtain ⟨p, hp, k⟩ := (((later_see g' m t).trans (later_cleanup _)).trans
      (later_cleanup _)).proposals q hq
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, p, hp, k.mutation⟩
    have := k.approvals x hx
    rw [none p hp] at this; cases this
  have full : ∀ p ∈ (cleanup (cleanup (g'.see m t))).proposals,
      passesFull (cleanup (cleanup (g'.see m t))) p = false :=
    fun p hp => passesFull_none (noApprovals p hp).1
  have j := judge_quiet (skew := skew) (t := t) full
  have result : group C skew (s'.chain gid) =
      { (Sovereign.judge skew (cleanup (g'.see m t)) t).1 with last := t } := by
    rw [hgroup, step_group, direct', htime]
  have sound' := hi'.sound gid
  rw [result, j] at sound' ⊢
  have marked : ∀ q ∈ (cleanup (cleanup (g'.see m t))).proposals.map
        (mark skew (cleanup (cleanup (g'.see m t))) t),
      ∃ r ∈ (cleanup (cleanup (g'.see m t))).proposals,
        q.approvals = [] ∧ q.due = Option.none ∧ q.mutation = r.mutation := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    refine ⟨r, hr, (noApprovals r hr).1, ?_, rfl⟩
    show (if _ then _ else Option.none) = Option.none
    rw [passesPresent_none (noApprovals r hr).1]; rfl
  refine ⟨
    { sound := sound'
      member := w'.member
      safe := fun q hq => ?_
      now_le := by show t ≤ t + S + 2; omega
      seen := fun x hx => ?_
      silence := w'.silence
      proposed := fun q hq c hc => ?_
      idle := fun q hq => ?_ }, ?_⟩
  · obtain ⟨r, hr, _, _, e⟩ := marked q hq
    obtain ⟨p, hp, e'⟩ := (noApprovals r hr).2
    rw [e, e']; exact w'.safe p hp
  · show upd g'.seen m t x ≤ t
    by_cases h : x = m
    · subst h; exact Nat.le_of_eq (upd_same _ _ _)
    · rw [upd_other _ _ h]; exact w'.seen x hx
  · obtain ⟨r, hr, _, _, e⟩ := marked q hq
    obtain ⟨p, hp, e'⟩ := (noApprovals r hr).2
    exact w'.proposed p hp c (e' ▸ e ▸ hc)
  · obtain ⟨_, _, h1, h2, _⟩ := marked q hq
    exact ⟨h1, h2⟩
  · refine Nat.le_trans (Nat.max_le.mpr ⟨?_, foldr_max_le fun x hx => ?_⟩)
      (longest_aged (f := (·.wait)) aged)
    · exact Nat.le_max_left _ _
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, hr, _, _, e⟩ := marked q hq
      obtain ⟨p, hp, e'⟩ := (noApprovals r hr).2
      refine Nat.le_trans (le_foldr_max ?_) (Nat.le_max_right _ _)
      exact List.mem_map.mpr ⟨p, hp, by rw [e, e']⟩

/-- Never stalls, first half. From any reachable group, a member whose key
    works and with no removal of them open can, by their own actions alone, be
    a present admin — no later than the latest instant the group has recorded,
    plus twice the longest silence and the longest wait, in force or
    proposed. -/
theorem becomes_admin {skew : Nat} {judge : Judge} {s : State}
    (reach : Reachable C skew judge s) {m : Ident} (hk : KeyWorks C m) (gid : GroupId)
    (hm : m ∈ (group C skew (s.chain gid)).members)
    (hsafe : ∀ p ∈ (group C skew (s.chain gid)).proposals, p.mutation ≠ .remove m) :
    ∃ s' u, OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      Calm m u (group C skew (s'.chain gid)) ∧
      m ∈ (group C skew (s'.chain gid)).admins ∧
      u ≤ latest (group C skew (s.chain gid)) +
        2 * longest (·.silence) (group C skew (s.chain gid)) + 4 + skew +
        longest (·.wait) (group C skew (s.chain gid)) := by
  have hi := inv_reachable C reach
  have clean := cleaned_group C skew (s.chain gid)
  generalize hg : group C skew (s.chain gid) = g at *
  let H := latest g
  let S := longest (·.silence) g
  have seenH : ∀ x ∈ g.members, g.seen x ≤ H := fun x hx => by
    have := le_foldr_max (List.mem_map.mpr ⟨x, hx, rfl⟩ :
      g.seen x ∈ g.members.map g.seen)
    simp only [H, latest]; omega
  have sound : Sound g := hg ▸ hi.sound gid
  have f : Fading m H S (H + S + 2) g.last g :=
    { sound := sound
      cleaned := clean
      member := hm
      safe := hsafe
      now_le := by simp only [H, latest]; omega
      seen := fun x hx => Nat.le_trans (seenH x hx) (by omega)
      silence := Nat.le_max_left _ _
      proposed := fun p hp c hc => by
        refine Nat.le_trans (le_foldr_max ?_) (Nat.le_max_right _ _)
        exact List.mem_map.mpr ⟨p, hp, by rw [hc]⟩
      stale := fun p hp x hx =>
        ⟨seenH x (List.mem_filter.mp (approver_present sound clean hp hx)).1,
          by simp only [H, latest]; omega⟩ }
  obtain ⟨s₀, run₀, hi₀, w₀, wait₀⟩ :=
    fade_up C (judge := judge) hi hk gid (hg ▸ f) (Nat.le_refl _)
  rw [hg] at wait₀
  obtain ⟨s₁, run₁, hi₁, calm₁, conf₁⟩ :=
    wake_up C (judge := judge) hi₀ hk gid w₀ (Nat.le_refl _)
  have run₁ := run₀.trans run₁
  have wait₁ : (group C skew (s₁.chain gid)).config.wait ≤ longest (·.wait) g := by
    rw [conf₁]
    exact Nat.le_trans (longest_config (f := (·.wait))
      (aged_advance skew (group C skew (s₀.chain gid)) _)) wait₀
  by_cases hadmin : m ∈ (group C skew (s₁.chain gid)).admins
  · refine ⟨s₁, H + S + 2 + S + 2, run₁, hi₁, calm₁, hadmin, ?_⟩
    simp only [H, S]; omega
  · have noAdmins : (group C skew (s₁.chain gid)).presentAdmins = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx h => ?_
      have := calm₁.alone x (calm₁.sound.admins_members x hx) h
      subst this; exact hadmin hx
    have valid : (Mutation.elect m).validAt (group C skew (s₁.chain gid)) = true := by
      have guard : (group C skew (s₁.chain gid)).members.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem calm₁.member)
      simp [Mutation.validAt, Mutation.apply, Group.see, Group.roster, guardOk,
        noAdmins, calm₁.here, calm₁.member, hadmin]
    obtain ⟨s₂, u, run₂, hi₂, hu, _, done⟩ :=
      enact_alone C (judge := judge) hi₁ hk gid calm₁ (.elect m) (by simpa using hadmin)
        rfl valid (by intro h; cases h) (by intro h; cases h)
    refine ⟨s₂, u, run₁.trans run₂, hi₂, done.calm (fun _ h => by cases h), done.effect, ?_⟩
    simp only [H, S] at hu ⊢; omega

/-- Never stalls, second half. Once alone and admin, `m` can have any valid
    removal of someone else, grant, revocation or settings change enacted by
    their own actions, within one wait. The one exception: with three or more
    admins, `m` has no say on the end of their own admin role. -/
theorem admin_enacts {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s)
    {m : Ident} (hk : KeyWorks C m) (gid : GroupId) {t : Nat}
    (c : Calm m t (group C skew (s.chain gid)))
    (hadmin : m ∈ (group C skew (s.chain gid)).admins) (mu : Mutation)
    (hmu : mu.isElect = false) (hconf : mu.configOk skew = true)
    (hvalid : mu.validAt (group C skew (s.chain gid)) = true)
    (hsafe : mu ≠ .remove m)
    (hown : mu = .revoke m → (group C skew (s.chain gid)).admins.length < 3) :
    ∃ s' u, OwnRun C skew judge m gid s s' ∧ Inv C skew s' ∧
      u ≤ t + skew + (group C skew (s.chain gid)).config.wait ∧
      Effect (group C skew (s'.chain gid)) mu ∧
      m ∈ (group C skew (s'.chain gid)).members ∧
      (group C skew (s'.chain gid)).last = u := by
  obtain ⟨s', u, run, hi', hu, _, done⟩ :=
    enact_alone C (judge := judge) hi hk gid c mu (by simpa [hmu] using hadmin)
      hconf hvalid hsafe hown
  exact ⟨s', u, run, hi', hu, done.effect, done.member, done.last⟩

end

/-- The assumption on the member's key is satisfiable: the scenarios' instance
    that accepts every signature meets it. -/
theorem keyWorks_anySig (m : Ident) : KeyWorks Trace.anySig m :=
  fun _ _ _ _ _ => ⟨m, rfl⟩

end KelGroups.Sovereign
