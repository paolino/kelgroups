/-
  KelGroups.Sovereign.Effects — what every operation of the group machine
  keeps: who can be a member afterwards, which proposals survive, and the
  soundness of the group (admins are members, a group with members has an
  admin, approvals come from present signers).
-/
import KelGroups.Sovereign.Admission

namespace KelGroups.Sovereign

open KERI.Crypto

@[simp] theorem upd_same {β : Type} (f : Nat → β) (i : Nat) (v : β) :
    upd f i v i = v := by
  simp [upd]

theorem upd_other {β : Type} (f : Nat → β) {i j : Nat} (v : β) (h : j ≠ i) :
    upd f i v j = f j := by
  simp [upd, h]

theorem see_here (g : Group) (x y : Ident) (t : Nat) :
    (g.see x t).here y = true ↔ y = x ∨ g.here y = true := by
  show upd g.here x true y = true ↔ _
  unfold upd
  by_cases h : y = x <;> simp [h]

/-! ## Soundness and the passage from one group to a later one -/

/-- What every group of a replayed chain satisfies. -/
structure Sound (g : Group) : Prop where
  admins_members : ∀ y ∈ g.admins, y ∈ g.members
  guard : g.members ≠ [] → g.admins ≠ []
  members_nodup : g.members.Nodup
  admins_nodup : g.admins.Nodup
  approvals_here : ∀ p ∈ g.proposals, ∀ x ∈ p.approvals, g.here x = true
  timed : g.members ≠ [] → 0 < g.config.silence ∧ 0 < g.config.wait
  configs : ∀ p ∈ g.proposals, ∀ c, p.mutation = .configure c → 0 < c.silence ∧ 0 < c.wait

theorem sound_none : Sound Group.none := by
  constructor <;> simp [Group.none]

/-- `q` is the proposal `p`, perhaps with fewer approvals. -/
structure Kept (p q : Proposal) : Prop where
  id : q.id = p.id
  proposer : q.proposer = p.proposer
  mutation : q.mutation = p.mutation
  due : q.due = p.due
  approvals : ∀ x ∈ q.approvals, x ∈ p.approvals

theorem Kept.refl (p : Proposal) : Kept p p := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem Kept.trans {p q r : Proposal} (h : Kept p q) (k : Kept q r) : Kept p r :=
  ⟨k.id.trans h.id, k.proposer.trans h.proposer, k.mutation.trans h.mutation,
    k.due.trans h.due, fun x hx => h.approvals x (k.approvals x hx)⟩

/-- What holds between a group and the group after anything that is not an
    action's own effect or the judging of new waits. -/
structure Later (g g' : Group) : Prop where
  members : ∀ x ∈ g'.members, x ∈ g.members
  proposals : ∀ q ∈ g'.proposals, ∃ p ∈ g.proposals, Kept p q
  config : g'.config = g.config ∨ ∃ p ∈ g.proposals, p.mutation = .configure g'.config
  last : g'.last = g.last
  sound : Sound g → Sound g'
  /-- Proposals are only closed, never opened or given another id. -/
  ids : (g'.proposals.map Proposal.id).Sublist (g.proposals.map Proposal.id)

theorem Later.refl (g : Group) : Later g g :=
  ⟨fun _ h => h, fun q h => ⟨q, h, .refl q⟩, .inl rfl, rfl, id, .refl _⟩

theorem Later.trans {g g' g'' : Group} (h : Later g g') (k : Later g' g'') :
    Later g g'' where
  members x hx := h.members x (k.members x hx)
  proposals r hr := by
    obtain ⟨q, hq, hqr⟩ := k.proposals r hr
    obtain ⟨p, hp, hpq⟩ := h.proposals q hq
    exact ⟨p, hp, hpq.trans hqr⟩
  config := by
    rcases k.config with e | ⟨q, hq, hm⟩
    · rw [e]; exact h.config
    · obtain ⟨p, hp, hpq⟩ := h.proposals q hq
      exact .inr ⟨p, hp, by rw [← hpq.mutation]; exact hm⟩
  last := k.last.trans h.last
  sound s := k.sound (h.sound s)
  ids := k.ids.trans h.ids

/-- Changing only the proposals, each to one it keeps. -/
theorem later_proposals (g : Group) (ps : List Proposal)
    (h : ∀ q ∈ ps, ∃ p ∈ g.proposals, Kept p q)
    (sub : (ps.map Proposal.id).Sublist (g.proposals.map Proposal.id)) :
    Later g { g with proposals := ps } where
  ids := sub
  members _ hx := hx
  proposals := h
  config := .inl rfl
  last := rfl
  sound s :=
    { admins_members := s.admins_members
      guard := s.guard
      members_nodup := s.members_nodup
      admins_nodup := s.admins_nodup
      approvals_here := fun q hq x hx => by
        obtain ⟨p, hp, k⟩ := h q hq
        exact s.approvals_here p hp x (k.approvals x hx)
      timed := s.timed
      configs := fun q hq c hc => by
        obtain ⟨p, hp, k⟩ := h q hq
        exact s.configs p hp c (by rw [← k.mutation]; exact hc) }

theorem later_see (g : Group) (x : Ident) (t : Nat) : Later g (g.see x t) where
  ids := .refl _
  members _ h := h
  proposals q h := ⟨q, h, .refl q⟩
  config := .inl rfl
  last := rfl
  sound s :=
    { admins_members := s.admins_members
      guard := s.guard
      members_nodup := s.members_nodup
      admins_nodup := s.admins_nodup
      approvals_here := fun p hp y hy =>
        (see_here g x y t).mpr (.inr (s.approvals_here p hp y hy))
      timed := s.timed
      configs := s.configs }

theorem later_cleanup (g : Group) : Later g (cleanup g) := by
  unfold cleanup
  refine later_proposals g _ (fun q hq => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, (List.mem_filter.mp hp).1,
      ⟨rfl, rfl, rfl, rfl, fun x hx => (List.mem_filter.mp hx).1⟩⟩
  · rw [List.map_map]
    exact List.filter_sublist.map _

theorem later_hush (g : Group) (t : Nat) (who : List Ident) :
    Later g (hush g t who).1 := by
  unfold hush
  split
  · exact .refl g
  · have kept : ∀ q ∈ (g.proposals.map fun p =>
        { p with approvals := p.approvals.filter (!who.contains ·) }),
        ∃ p ∈ g.proposals, Kept p q ∧ ∀ x ∈ q.approvals, who.contains x = false := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      refine ⟨p, hp, ⟨rfl, rfl, rfl, rfl, fun x hx => (List.mem_filter.mp hx).1⟩, ?_⟩
      intro x hx
      simpa using (List.mem_filter.mp hx).2
    refine
      { members := fun _ h => h
        proposals := fun q hq => let ⟨p, hp, k, _⟩ := kept q hq; ⟨p, hp, k⟩
        config := .inl rfl
        last := rfl
        sound := fun s => ?_
        ids := by rw [List.map_map]; exact List.Sublist.refl _ }
    exact
      { admins_members := s.admins_members
        guard := s.guard
        members_nodup := s.members_nodup
        admins_nodup := s.admins_nodup
        approvals_here := fun q hq x hx => by
          obtain ⟨p, hp, k, hw⟩ := kept q hq
          show (g.here x && !who.contains x) = true
          rw [s.approvals_here p hp x (k.approvals x hx), hw x hx]
          rfl
        timed := s.timed
        configs := fun q hq c hc => by
          obtain ⟨p, hp, k, _⟩ := kept q hq
          exact s.configs p hp c (by rw [← k.mutation]; exact hc) }

theorem later_lapse (g : Group) (t : Nat) : Later g (lapse g t).1 := later_hush g t _

/-! ## Taking effect -/

theorem apply_proposals (g : Group) (t : Nat) (m : Mutation) :
    (m.apply g t).proposals = g.proposals := by cases m <;> rfl

theorem apply_last (g : Group) (t : Nat) (m : Mutation) :
    (m.apply g t).last = g.last := by cases m <;> rfl

theorem apply_roster_time (g : Group) (t : Nat) (m : Mutation) :
    (m.apply g t).roster = (m.apply g 0).roster := by cases m <;> rfl

theorem apply_members (g : Group) (t : Nat) (m : Mutation) :
    ∀ x ∈ (m.apply g t).members, x ∈ g.members := by
  intro x hx
  cases m with
  | remove y => exact (List.mem_filter.mp hx).1
  | grant y => exact hx
  | revoke y => exact hx
  | configure c => exact hx
  | move a => exact hx
  | elect y => exact hx

theorem guardOk_spec {r : Roster} (h : guardOk r = true) :
    r.members ≠ [] → r.admins ≠ [] := by
  intro hm ha
  simp [guardOk, ha] at h
  exact hm h

theorem apply_sound {g : Group} {t : Nat} {m : Mutation} (s : Sound g)
    (hv : m.validAt g = true) (hc : ∀ c, m = .configure c → 0 < c.silence ∧ 0 < c.wait) :
    Sound (m.apply g t) := by
  have hguard : guardOk (m.apply g t).roster = true := by
    rw [apply_roster_time]
    unfold Mutation.validAt at hv
    exact (Bool.and_eq_true _ _ ▸ hv).2
  have gd := guardOk_spec hguard
  have promoted : ∀ x, x ∈ g.members → g.admins.contains x = false →
      Sound { g.see x t with admins := x :: g.admins } := by
    intro x hx hn
    have hna : x ∉ g.admins := by simpa using hn
    exact
      { admins_members := fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact s.admins_members y hy
        guard := fun _ => List.cons_ne_nil _ _
        members_nodup := s.members_nodup
        admins_nodup := List.nodup_cons.mpr ⟨hna, s.admins_nodup⟩
        approvals_here := fun p hp y hy =>
          (see_here g x y t).mpr (.inr (s.approvals_here p hp y hy))
        timed := s.timed
        configs := s.configs }
  cases m with
  | remove x =>
    exact
      { admins_members := fun y hy => by
          have := List.mem_filter.mp hy
          exact List.mem_filter.mpr ⟨s.admins_members y this.1, this.2⟩
        guard := gd
        members_nodup := s.members_nodup.sublist List.filter_sublist
        admins_nodup := s.admins_nodup.sublist List.filter_sublist
        approvals_here := s.approvals_here
        timed := fun h => s.timed fun e => h (by simp [Mutation.apply, e])
        configs := s.configs }
  | grant x =>
    simp [Mutation.validAt] at hv
    exact promoted x hv.1.1 (by simpa using hv.1.2)
  | revoke x =>
    exact
      { admins_members := fun y hy => s.admins_members y (List.mem_filter.mp hy).1
        guard := gd
        members_nodup := s.members_nodup
        admins_nodup := s.admins_nodup.sublist List.filter_sublist
        approvals_here := s.approvals_here
        timed := s.timed
        configs := s.configs }
  | configure c =>
    exact
      { admins_members := s.admins_members
        guard := s.guard
        members_nodup := s.members_nodup
        admins_nodup := s.admins_nodup
        approvals_here := s.approvals_here
        timed := fun _ => hc c rfl
        configs := s.configs }
  | move a =>
    exact
      { admins_members := s.admins_members
        guard := s.guard
        members_nodup := s.members_nodup
        admins_nodup := s.admins_nodup
        approvals_here := s.approvals_here
        timed := s.timed
        configs := s.configs }
  | elect x =>
    simp [Mutation.validAt] at hv
    exact promoted x hv.1.1.1.1 (by simpa using hv.1.1.1.2)

theorem later_enact {g : Group} {t : Nat} {p : Proposal} (hp : p ∈ g.proposals) :
    Later g (enact g t p).1 := by
  have h₀ : Later g { g with proposals := g.proposals.filter (·.id != p.id) } :=
    later_proposals g _ (fun q hq => ⟨q, (List.mem_filter.mp hq).1, .refl q⟩)
      (List.filter_sublist.map _)
  unfold enact
  simp only
  split
  · rename_i hv
    refine Later.trans (g' := p.mutation.apply
        { g with proposals := g.proposals.filter (·.id != p.id) } t) ?_
      ((later_cleanup _).trans (later_lapse _ t))
    refine
      { members := apply_members _ t _
        proposals := fun q hq => ?_
        config := ?_
        last := apply_last _ t _
        sound := fun s => apply_sound (h₀.sound s) hv fun c e => s.configs p hp c e
        ids := by rw [apply_proposals]; exact List.filter_sublist.map _ }
    · rw [apply_proposals] at hq
      exact ⟨q, (List.mem_filter.mp hq).1, .refl q⟩
    · cases hm : p.mutation with
      | configure c => exact .inr ⟨p, hp, hm⟩
      | move a => exact .inl rfl
      | remove x => exact .inl rfl
      | grant x => exact .inl rfl
      | revoke x => exact .inl rfl
      | elect x => exact .inl rfl
  · exact h₀

theorem later_enactFull (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening), Later acc.1 (enactFull t n acc).1 := by
  intro n
  induction n with
  | zero => intro acc; exact .refl _
  | succ n ih =>
    intro acc
    unfold enactFull
    split
    · exact .refl _
    · rename_i p hp
      exact (later_enact (t := t) (List.mem_of_find?_eq_some hp)).trans
        (ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2))

/-! ## Time passing -/

theorem earliest_eq_none {α : Type} {l : List (Nat × α)} (h : earliest l = none) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    unfold earliest at h
    split at h
    · cases h
    · split at h <;> cases h

theorem earliest_mem {α : Type} :
    ∀ {l : List (Nat × α)} {y}, earliest l = some y → y ∈ l := by
  intro l
  induction l with
  | nil => intro y h; cases h
  | cons x xs ih =>
    intro y h
    unfold earliest at h
    split at h
    · cases h; exact List.mem_cons_self
    · rename_i z hz
      split at h <;> cases h
      · exact List.mem_cons_of_mem _ (ih hz)
      · exact List.mem_cons_self

theorem earliest_le {α : Type} :
    ∀ {l : List (Nat × α)} {y}, earliest l = some y → ∀ x ∈ l, y.1 ≤ x.1 := by
  intro l
  induction l with
  | nil => intro y h; cases h
  | cons x xs ih =>
    intro y h w hw
    unfold earliest at h
    split at h
    · rename_i hn
      cases h
      rw [earliest_eq_none hn] at hw
      simp at hw; subst hw; exact Nat.le_refl _
    · rename_i z hz
      split at h <;> cases h
      · rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · exact ih hz w hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.le_refl _
        · have := ih hz w hw; omega

theorem mem_silences {g : Group} {now t i : Nat} {x : Ident} :
    (i, x) ∈ silences g now t ↔
      x ∈ g.presentMembers ∧ i = max now (g.seen x + g.config.silence + 1) ∧ i ≤ t := by
  unfold silences
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, h⟩
    split at h
    · rename_i hle
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hy, rfl, hle⟩
    · cases h
  · rintro ⟨hx, rfl, hle⟩
    exact ⟨x, hx, by simp [hle]⟩

theorem mem_deadlines {g : Group} {now t i : Nat} {p : Proposal} :
    (i, p) ∈ deadlines g now t ↔
      p ∈ g.proposals ∧ ∃ d, p.due = some d ∧ i = max now d ∧ i ≤ t := by
  unfold deadlines
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, h⟩
    cases hd : q.due with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.bind_some] at h
      split at h
      · rename_i hle
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hq, d, hd, rfl, hle⟩
      · cases h
  · rintro ⟨hp, d, hd, rfl, hle⟩
    exact ⟨p, hp, by simp [hd, hle]⟩

theorem nextTick_none {g : Group} {now t : Nat} (h : nextTick g now t = none) :
    silences g now t = [] ∧ deadlines g now t = [] := by
  unfold nextTick at h
  simp only at h
  split at h
  · split at h <;> cases h
  · cases h
  · cases h
  · rename_i hq hd
    exact ⟨earliest_eq_none (Option.map_eq_none_iff.mp hq), earliest_eq_none hd⟩

/-- The next thing to happen is a silence, no later than any deadline, or a
    deadline. -/
theorem nextTick_some {g : Group} {now t i : Nat} {k : Tick}
    (h : nextTick g now t = some (i, k)) :
    (∃ who, k = .silence who ∧ who ≠ [] ∧ (∀ x ∈ who, (i, x) ∈ silences g now t) ∧
      ∀ e ∈ deadlines g now t, i ≤ e.1) ∨
    (∃ p, k = .deadline p ∧ (i, p) ∈ deadlines g now t) := by
  have quiet : ∀ s : Nat × Ident, earliest (silences g now t) = some s →
      (∀ x ∈ ((silences g now t).filter (·.1 == s.1)).map (·.2),
          (s.1, x) ∈ silences g now t) ∧
      ((silences g now t).filter (·.1 == s.1)).map (·.2) ≠ [] := by
    intro s hs
    refine ⟨fun x hx => ?_, fun hn => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hm, heq⟩ := List.mem_filter.mp he
      have : e.1 = s.1 := by simpa using heq
      rw [← this]; exact hm
    · have : s.2 ∈ ((silences g now t).filter (·.1 == s.1)).map (·.2) :=
        List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨earliest_mem hs, by simp⟩, rfl⟩
      rw [hn] at this; cases this
  unfold nextTick at h
  simp only at h
  split at h
  · rename_i s d hq hd
    obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp hq
    split at h
    · cases h
      exact .inr ⟨d.2, rfl, earliest_mem hd⟩
    · rename_i hlt
      cases h
      refine .inl ⟨_, rfl, (quiet s' hs).2, (quiet s' hs).1, fun e he => ?_⟩
      have := earliest_le hd e he
      simp at hlt
      omega
  · rename_i s hq hd
    obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp hq
    cases h
    refine .inl ⟨_, rfl, (quiet s' hs).2, (quiet s' hs).1, fun e he => ?_⟩
    rw [earliest_eq_none hd] at he; cases he
  · rename_i d hq hd
    cases h
    exact .inr ⟨d.2, rfl, earliest_mem hd⟩
  · cases h

theorem nextTick_le {g : Group} {now t i : Nat} {k : Tick}
    (h : nextTick g now t = some (i, k)) : i ≤ t := by
  rcases nextTick_some h with ⟨who, rfl, hne, hin, _⟩ | ⟨p, rfl, hp⟩
  · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    exact (mem_silences.mp (hin y hy)).2.2
  · obtain ⟨_, _, _, _, hle⟩ := mem_deadlines.mp hp
    exact hle

theorem later_settle {g : Group} {now t i : Nat} {k : Tick}
    (h : nextTick g now t = some (i, k)) : Later g (settle g i k).1 := by
  rcases nextTick_some h with ⟨who, rfl, _⟩ | ⟨p, rfl, hp⟩
  · exact later_hush g i who
  · exact (later_enact (mem_deadlines.mp hp).1).trans (later_enactFull i _ _)

/-! ## A group further on -/

/-- `Later`, after waits may have been started as well: a wait already started
    is the same. -/
structure Aged (g g' : Group) : Prop where
  members : ∀ x ∈ g'.members, x ∈ g.members
  proposals : ∀ q ∈ g'.proposals, ∃ p ∈ g.proposals,
    Kept p { q with due := p.due } ∧ ∀ d, p.due = some d → q.due = some d
  config : g'.config = g.config ∨ ∃ p ∈ g.proposals, p.mutation = .configure g'.config
  last : g'.last = g.last
  sound : Sound g → Sound g'
  ids : (g'.proposals.map Proposal.id).Sublist (g.proposals.map Proposal.id)

theorem Later.aged {g g' : Group} (h : Later g g') : Aged g g' := by
  refine ⟨h.members, fun q hq => ?_, h.config, h.last, h.sound, h.ids⟩
  obtain ⟨p, hp, k⟩ := h.proposals q hq
  refine ⟨p, hp, ⟨k.id, k.proposer, k.mutation, rfl, k.approvals⟩, fun d hd => ?_⟩
  rw [k.due]; exact hd

theorem Aged.refl (g : Group) : Aged g g := (Later.refl g).aged

theorem Aged.trans {g g' g'' : Group} (h : Aged g g') (k : Aged g' g'') :
    Aged g g'' := by
  refine ⟨fun x hx => h.members x (k.members x hx), fun q hq => ?_, ?_,
    k.last.trans h.last, fun s => k.sound (h.sound s), k.ids.trans h.ids⟩
  · obtain ⟨p', hp', k', d'⟩ := k.proposals q hq
    obtain ⟨p, hp, kp, dp⟩ := h.proposals p' hp'
    exact ⟨p, hp,
      ⟨k'.id.trans kp.id, k'.proposer.trans kp.proposer,
        k'.mutation.trans kp.mutation, rfl,
        fun x hx => kp.approvals x (k'.approvals x hx)⟩,
      fun d hd => d' d (dp d hd)⟩
  · rcases k.config with e | ⟨p', hp', e⟩
    · rw [e]; exact h.config
    · obtain ⟨p, hp, kp, _⟩ := h.proposals p' hp'
      exact .inr ⟨p, hp, kp.mutation.symm.trans e⟩

/-- Starting waits changes nothing but waits that had not started. -/
theorem mem_start {skew : Nat} {g : Group} {t : Nat} {q : Proposal}
    (h : q ∈ (start skew g t).proposals) :
    ∃ p ∈ g.proposals, q = if p.due.isSome then p else mark skew g t p := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

theorem start_ids (skew : Nat) (g : Group) (t : Nat) :
    (start skew g t).proposals.map Proposal.id = g.proposals.map Proposal.id := by
  show (g.proposals.map _).map Proposal.id = _
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  show (if p.due.isSome then p else mark skew g t p).id = p.id
  split <;> rfl

theorem start_length (skew : Nat) (g : Group) (t : Nat) :
    (start skew g t).proposals.length = g.proposals.length :=
  List.length_map ..

/-- Where no wait is missing, starting the waits changes nothing. -/
theorem start_eq_self {skew : Nat} {g : Group} {t : Nat}
    (h : ∀ p ∈ g.proposals, p.due = none → passesPresent g p = false) :
    start skew g t = g := by
  have same : g.proposals.map (fun p => if p.due.isSome then p else mark skew g t p) =
      g.proposals := by
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    cases hd : p.due with
    | some d => rfl
    | none =>
      show mark skew g t p = p
      unfold mark
      rw [h p hp hd]
      cases p
      simp only at hd
      subst hd
      rfl
  unfold start
  rw [same]

theorem aged_start (skew : Nat) (g : Group) (t : Nat) : Aged g (start skew g t) := by
  have keep : ∀ q ∈ (start skew g t).proposals, ∃ p ∈ g.proposals,
      Kept p { q with due := p.due } ∧ ∀ d, p.due = some d → q.due = some d := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_start hq
    refine ⟨p, hp, ?_, fun d hd => by simp [hd]⟩
    split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩
  refine ⟨fun _ h => h, keep, .inl rfl, rfl, fun s => ?_,
    (start_ids skew g t) ▸ .refl _⟩
  exact
    { admins_members := s.admins_members
      guard := s.guard
      members_nodup := s.members_nodup
      admins_nodup := s.admins_nodup
      approvals_here := fun q hq x hx => by
        obtain ⟨p, hp, k, _⟩ := keep q hq
        exact s.approvals_here p hp x (k.approvals x hx)
      timed := s.timed
      configs := fun q hq c hc => by
        obtain ⟨p, hp, k, _⟩ := keep q hq
        exact s.configs p hp c (k.mutation.symm.trans hc) }

theorem aged_tick {skew : Nat} {g : Group} {now t i : Nat} {k : Tick}
    (h : nextTick g now t = some (i, k)) : Aged g (tick skew g i k).1 :=
  (later_settle h).aged.trans (aged_start skew _ i)

theorem advanceFrom_none {skew : Nat} {g : Group} {now t : Nat}
    (h : nextTick g now t = none) (n : Nat) :
    advanceFrom skew t n now g = (g, []) := by
  cases n with
  | zero => rfl
  | succ n => simp [advanceFrom, h]

theorem aged_advanceFrom (skew t : Nat) :
    ∀ (n now : Nat) (g : Group), Aged g (advanceFrom skew t n now g).1 := by
  intro n
  induction n with
  | zero => intro _ g; exact .refl g
  | succ n ih =>
    intro now g
    unfold advanceFrom
    split
    · exact .refl g
    · rename_i i k hk
      exact (aged_tick hk).trans (ih i _)

theorem aged_advance (skew : Nat) (g : Group) (t : Nat) :
    Aged g (advance skew g t).1 :=
  aged_advanceFrom skew t _ _ g

/-! ## One action -/

/-- The group on which an action has its effect: time has passed, the signer
    is present, and what that costs other proposals is gone. -/
def Group.ready (skew : Nat) (g : Group) (a : Action) : Group :=
  cleanup ((advance skew g a.time).1.see a.signer a.time)

theorem aged_ready (skew : Nat) (g : Group) (a : Action) :
    Aged g (g.ready skew a) :=
  ((aged_advance skew g a.time).trans (later_see _ _ _).aged).trans
    (later_cleanup _).aged

theorem ready_here (skew : Nat) (g : Group) (a : Action) :
    (g.ready skew a).here a.signer = true :=
  (see_here (advance skew g a.time).1 a.signer a.signer a.time).mpr (.inl rfl)

theorem step_group (idOf : Action → Digest) (skew : Nat) (g : Group) (a : Action) :
    (g.step idOf skew a).group =
      { (judge skew (direct (idOf a) (g.ready skew a) a) a.time).1 with last := a.time } :=
  rfl

/-- What judging keeps of a proposal: everything but its deadline. -/
theorem judge_proposals (skew : Nat) (g : Group) (t : Nat) :
    ∀ q ∈ (judge skew g t).1.proposals, ∃ p ∈ g.proposals,
      q.id = p.id ∧ q.proposer = p.proposer ∧ q.mutation = p.mutation ∧
      ∀ x ∈ q.approvals, x ∈ p.approvals := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨p, hp, k⟩ :=
    ((later_cleanup g).trans
      (later_enactFull t g.proposals.length (cleanup g, []))).proposals
      r hr
  exact ⟨p, hp, k.id, k.proposer, k.mutation, k.approvals⟩

theorem judge_later (g : Group) (t : Nat) :
    Later g (enactFull t g.proposals.length (cleanup g, [])).1 :=
  (later_cleanup g).trans
    (later_enactFull t g.proposals.length (cleanup g, []))

theorem judge_members (skew : Nat) (g : Group) (t : Nat) :
    ∀ x ∈ (judge skew g t).1.members, x ∈ g.members :=
  (judge_later g t).members

theorem judge_sound (skew : Nat) (g : Group) (t : Nat) (s : Sound g) :
    Sound (judge skew g t).1 := by
  have s' := (judge_later g t).sound s
  have keep : ∀ q ∈ (judge skew g t).1.proposals,
      ∃ p ∈ (enactFull t g.proposals.length (cleanup g, [])).1.proposals,
        q.mutation = p.mutation ∧ q.approvals = p.approvals := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, hp, rfl, rfl⟩
  exact
    { admins_members := s'.admins_members
      guard := s'.guard
      members_nodup := s'.members_nodup
      admins_nodup := s'.admins_nodup
      approvals_here := fun q hq x hx => by
        obtain ⟨p, hp, _, ha⟩ := keep q hq
        exact s'.approvals_here p hp x (ha ▸ hx)
      timed := s'.timed
      configs := fun q hq c hc => by
        obtain ⟨p, hp, hm, _⟩ := keep q hq
        exact s'.configs p hp c (hm ▸ hc) }

theorem direct_sound {skew : Nat} {ours : Ident → Bool} {g : Group} {a : Action}
    (id : Digest) (s : Sound (cleanup g)) (hm : membershipOk skew ours g a = true)
    (hs : (cleanup g).here a.signer = true) : Sound (direct id (cleanup g) a) := by
  have hmem : (cleanup g).members = g.members := rfl
  have hadm : (cleanup g).admins = g.admins := rfl
  unfold membershipOk at hm
  unfold direct
  cases hp : a.payload with
  | genesis c =>
    simp only [hp] at hm
    have hc : 0 < c.silence ∧ 0 < c.wait := by
      simp [Config.valid] at hm; omega
    exact
      { admins_members := fun _ h => h
        guard := fun _ => List.cons_ne_nil _ _
        members_nodup := by simp
        admins_nodup := by simp
        approvals_here := s.approvals_here
        timed := fun _ => hc
        configs := s.configs }
  | add x =>
    simp only [hp, Bool.and_eq_true] at hm
    have hadmin : a.signer ∈ (cleanup g).admins := by
      rw [hadm]; simpa using hm.1.1
    have hnew : x ∉ (cleanup g).members := by
      rw [hmem]; simpa using hm.1.2
    have hne : (cleanup g).members ≠ [] :=
      List.ne_nil_of_mem (s.admins_members _ hadmin)
    exact
      { admins_members := fun y hy => List.mem_cons_of_mem _ (s.admins_members y hy)
        guard := fun _ => List.ne_nil_of_mem hadmin
        members_nodup := List.nodup_cons.mpr ⟨hnew, s.members_nodup⟩
        admins_nodup := s.admins_nodup
        approvals_here := fun p hp y hy =>
          (see_here _ x y a.time).mpr (.inr (s.approvals_here p hp y hy))
        timed := fun _ => s.timed hne
        configs := s.configs }
  | leave =>
    simp only [hp] at hm
    have gd := guardOk_spec hm
    simp only [direct, hp, Group.roster] at gd
    exact
      { admins_members := fun y hy => by
          have := List.mem_filter.mp hy
          exact List.mem_filter.mpr ⟨s.admins_members y this.1, this.2⟩
        guard := gd
        members_nodup := s.members_nodup.sublist List.filter_sublist
        admins_nodup := s.admins_nodup.sublist List.filter_sublist
        approvals_here := s.approvals_here
        timed := fun h => s.timed fun e => h (by simp [e])
        configs := s.configs }
  | propose m =>
    simp only [hp, Bool.and_eq_true] at hm
    exact
      { admins_members := s.admins_members
        guard := s.guard
        members_nodup := s.members_nodup
        admins_nodup := s.admins_nodup
        approvals_here := fun p hmemp y hy => by
          rcases List.mem_append.mp hmemp with h | h
          · exact s.approvals_here p h y hy
          · simp at h; subst h; cases hy
        timed := s.timed
        configs := fun p hmemp c hc => by
          rcases List.mem_append.mp hmemp with h | h
          · exact s.configs p h c hc
          · simp at h; subst h
            simp only at hc
            have := hm.1.2
            rw [hc] at this
            simp [Mutation.configOk, Config.valid] at this
            omega }
  | approve i =>
    have grown : ∀ q ∈ ((cleanup g).proposals.map fun p =>
        if p.id == i then { p with approvals := p.approvals ++ [a.signer] } else p),
        ∃ p ∈ (cleanup g).proposals, q.mutation = p.mutation ∧
          ∀ x ∈ q.approvals, x ∈ p.approvals ∨ x = a.signer := by
      intro q hq
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hq
      refine ⟨p, hpm, ?_, fun x hx => ?_⟩
      · split <;> rfl
      · split at hx
        · simpa using hx
        · exact .inl hx
    exact
      { admins_members := s.admins_members
        guard := s.guard
        members_nodup := s.members_nodup
        admins_nodup := s.admins_nodup
        approvals_here := fun q hq x hx => by
          obtain ⟨p, hpm, _, ha⟩ := grown q hq
          rcases ha x hx with h | rfl
          · exact s.approvals_here p hpm x h
          · exact hs
        timed := s.timed
        configs := fun q hq c hc => by
          obtain ⟨p, hpm, he, _⟩ := grown q hq
          exact s.configs p hpm c (he ▸ hc) }
  | present => exact s
  | app d => exact s

/-- A step whose action meets the group rules keeps the group sound. -/
theorem step_sound {idOf : Action → Digest} {skew : Nat} {ours : Ident → Bool}
    {g : Group} {a : Action} (s : Sound g)
    (hm : membershipOk skew ours ((advance skew g a.time).1.see a.signer a.time) a = true) :
    Sound (g.step idOf skew a).group := by
  have sr : Sound (g.ready skew a) := (aged_ready skew g a).sound s
  have sd : Sound (direct (idOf a) (g.ready skew a) a) :=
    direct_sound _ sr hm (ready_here skew g a)
  have sj := judge_sound skew _ a.time sd
  rw [step_group]
  exact
    { admins_members := sj.admins_members
      guard := sj.guard
      members_nodup := sj.members_nodup
      admins_nodup := sj.admins_nodup
      approvals_here := sj.approvals_here
      timed := sj.timed
      configs := sj.configs }

/-- A member after a step was one before, or was just added, or founded the
    group. -/
theorem step_members {idOf : Action → Digest} {skew : Nat} {g : Group} {a : Action}
    {x : Ident} (h : x ∈ (g.step idOf skew a).group.members) :
    x ∈ g.members ∨ a.payload = .add x ∨
      ((∃ c, a.payload = .genesis c) ∧ a.signer = x) := by
  rw [step_group] at h
  have hd := judge_members skew _ a.time x h
  have old : x ∈ (g.ready skew a).members → x ∈ g.members := (aged_ready skew g a).members x
  unfold direct at hd
  cases hp : a.payload with
  | genesis c =>
    simp only [hp] at hd
    simp at hd
    exact .inr (.inr ⟨⟨c, rfl⟩, hd.symm⟩)
  | add y =>
    simp only [hp] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact .inr (.inl rfl)
    · exact .inl (old hd)
  | leave => simp only [hp] at hd; exact .inl (old (List.mem_filter.mp hd).1)
  | propose m => simp only [hp] at hd; exact .inl (old hd)
  | approve i => simp only [hp] at hd; exact .inl (old hd)
  | present => simp only [hp] at hd; exact .inl (old hd)
  | app d => simp only [hp] at hd; exact .inl (old hd)

/-- An action closes proposals or keeps them; only its own may be new, and is
    the last. -/
theorem step_ids (idOf : Action → Digest) (skew : Nat) (g : Group) (a : Action) :
    ((g.step idOf skew a).group.proposals.map Proposal.id).Sublist
      (g.proposals.map Proposal.id ++ [idOf a]) := by
  have own : ((direct (idOf a) (g.ready skew a) a).proposals.map Proposal.id).Sublist
      ((g.ready skew a).proposals.map Proposal.id ++ [idOf a]) := by
    unfold direct
    cases hp : a.payload
    case propose m => simp
    case approve i =>
      have same : ∀ p : Proposal,
          (if p.id == i then { p with approvals := p.approvals ++ [a.signer] } else p).id
            = p.id := fun p => by split <;> rfl
      simp only [List.map_map, Function.comp_def, same]
      exact List.sublist_append_left _ _
    all_goals exact List.sublist_append_left _ _
  have judged : ((g.step idOf skew a).group.proposals.map Proposal.id).Sublist
      ((direct (idOf a) (g.ready skew a) a).proposals.map Proposal.id) := by
    rw [step_group]
    show ((List.map _ _).map Proposal.id).Sublist _
    rw [List.map_map]
    exact (judge_later _ a.time).ids
  exact (judged.trans own).trans ((aged_ready skew g a).ids.append (.refl _))

/-- A proposal open after a step was open before, gaining at most the signer's
    approval of it, or was opened by this action and has none. -/
theorem step_proposals {idOf : Action → Digest} {skew : Nat} {g : Group} {a : Action}
    {q : Proposal} (h : q ∈ (g.step idOf skew a).group.proposals) :
    (∃ p ∈ g.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
        ∀ x ∈ q.approvals,
          x ∈ p.approvals ∨ (x = a.signer ∧ a.payload = .approve q.id)) ∨
    (q.id = idOf a ∧ q.approvals = []) := by
  rw [step_group] at h
  obtain ⟨d, hd, hid, _, hmut, happ⟩ := judge_proposals skew _ a.time q h
  have old : ∀ r ∈ (g.ready skew a).proposals, ∃ p ∈ g.proposals,
      r.id = p.id ∧ r.mutation = p.mutation ∧
        ∀ x ∈ r.approvals, x ∈ p.approvals := fun r hr => by
    obtain ⟨p, hp, k, _⟩ := (aged_ready skew g a).proposals r hr
    exact ⟨p, hp, k.id, k.mutation, k.approvals⟩
  have same : d ∈ (g.ready skew a).proposals →
      ∃ p ∈ g.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
        ∀ x ∈ q.approvals,
          x ∈ p.approvals ∨ (x = a.signer ∧ a.payload = .approve q.id) := by
    intro hm
    obtain ⟨p, hp, ki, km, ka⟩ := old d hm
    exact ⟨p, hp, hid.trans ki, hmut.trans km,
      fun x hx => .inl (ka x (happ x hx))⟩
  unfold direct at hd
  cases hp : a.payload with
  | genesis c => simp only [hp] at hd; exact .inl (hp ▸ same hd)
  | add y => simp only [hp] at hd; exact .inl (hp ▸ same hd)
  | leave => simp only [hp] at hd; exact .inl (hp ▸ same hd)
  | present => simp only [hp] at hd; exact .inl (hp ▸ same hd)
  | app n => simp only [hp] at hd; exact .inl (hp ▸ same hd)
  | propose m =>
    simp only [hp] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact .inl (hp ▸ same hd)
    · simp at hd; subst hd
      refine .inr ⟨hid, ?_⟩
      exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => by cases happ x hx
  | approve i =>
    simp only [hp] at hd
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    obtain ⟨p, hpm, ki, km, ka⟩ := old r hr
    split at hid <;> rename_i hri
    · simp only [hri, if_true] at happ hmut
      have hri' : r.id = i := by simpa using hri
      refine .inl ⟨p, hpm, hid.trans ki, hmut.trans km, fun x hx => ?_⟩
      rcases List.mem_append.mp (happ x hx) with hx' | hx'
      · exact .inl (ka x hx')
      · simp at hx'
        exact .inr ⟨hx', by rw [hid, hri']⟩
    · simp only [hri] at happ hmut
      exact .inl ⟨p, hpm, hid.trans ki, hmut.trans km,
        fun x hx => .inl (ka x (happ x hx))⟩

end KelGroups.Sovereign
