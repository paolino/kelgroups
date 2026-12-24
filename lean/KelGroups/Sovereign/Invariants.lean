/-
  KelGroups.Sovereign.Invariants — effects of each server step and the state
  invariant every reachable state satisfies.
-/
import KelGroups.Sovereign.Effects
import KelGroups.Sovereign.Line

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

theorem admit_some {skew : Nat} {judge : Judge} {now : Nat} {s s' : State} {a : Action} :
    admit C skew judge now s a = some s' ↔
      Admissible C skew judge now s a ∧ s' = s.append a := by
  unfold admit
  by_cases h : Admissible C skew judge now s a <;> simp [h, eq_comm]

theorem admit_none {skew : Nat} {judge : Judge} {now : Nat} {s : State} {a : Action} :
    admit C skew judge now s a = none ↔ ¬ Admissible C skew judge now s a := by
  unfold admit
  by_cases h : Admissible C skew judge now s a <;> simp [h]

theorem rotate_some {s s' : State} {r : Rotation} (h : rotate C s r = some s') :
    tip C (s.kel r.pfx) = some r.p ∧
    s' = { s with kel := upd s.kel r.pfx (s.kel r.pfx ++ [.rot r]) } := by
  unfold rotate at h
  split at h
  · rename_i hc
    simp at hc h
    exact ⟨hc.2, h.symm⟩
  · cases h

theorem host_some {s s' : State} {e : Inception} (h : host C s e = some s') :
    s.kel e.pfx = [] ∧ s' = { s with kel := upd s.kel e.pfx [.icp e] } := by
  unfold host at h
  split at h
  · rename_i hc
    simp at hc h
    exact ⟨hc.1, h.symm⟩
  · cases h

theorem tip_append (l : List Event) (e : Event) : tip C (l ++ [e]) = some (C.digest e) := by
  simp [tip]

theorem head_append (l : List Action) (a : Action) :
    head C (l ++ [a]) = some (C.digest (.ixn a)) := by
  simp [head]

/-- Replay is incremental: the group of a chain with one more action is one
    step on. -/
theorem group_append (skew : Nat) (l : List Action) (a : Action) :
    group C skew (l ++ [a]) = ((group C skew l).step (idOf C) skew a).group := by
  simp [group, replay, List.foldl_append]

theorem group_nil (skew : Nat) : group C skew [] = Group.none := rfl

theorem tip_some {l : List Event} {t : Digest} (h : tip C l = some t) :
    ∃ e, l.getLast? = some e ∧ C.digest e = t := by
  simp [tip] at h; exact h

/-- An admissible action has a member signer once time has passed, or founds an
    absent group. -/
theorem admissible_genesis {skew : Nat} {judge : Judge} {now : Nat} {s : State}
    {a : Action} (h : Admissible C skew judge now s a)
    (hg : a.payload.isGenesis = true) : s.chain a.gid = [] :=
  (h.2.2.2.1 hg).1

/-- The group rules an admissible action met. -/
theorem admissible_rules {skew : Nat} {judge : Judge} {now : Nat} {s : State}
    {a : Action} (h : Admissible C skew judge now s a) :
    (group C skew (s.chain a.gid)).last ≤ a.time ∧ a.time ≤ now ∧ now ≤ a.time + skew ∧
    (a.payload.isGenesis = true ∨
      a.signer ∈ (advance (group C skew (s.chain a.gid)) a.time).1.members) ∧
    membershipOk skew (hosted s)
      ((advance (group C skew (s.chain a.gid)) a.time).1.see a.signer a.time) a = true ∧
    appOk judge (s.chain a.gid) a = true := by
  have hg := h.2.2.2.2
  simp only [groupOk, fresh, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_iff_mem] at hg
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hm⟩, hr⟩, ha⟩ := hg
  exact ⟨h1, h2, h3, hm, hr, ha⟩

theorem member_of_nonempty_chain {skew : Nat} {l : List Action} {x : Ident}
    (h : x ∈ (group C skew l).members) : l ≠ [] := by
  rintro rfl; cases h

/-- Every step only appends to KELs and chains. -/
theorem step_prefix (skew : Nat) (judge : Judge) (s : State) (op : Op) :
    (∀ i, s.kel i <+: (step C skew judge s op).kel i) ∧
    (∀ g, s.chain g <+: (step C skew judge s op).chain g) := by
  cases op with
  | host e =>
    simp only [step]
    cases h : host C s e with
    | none => simp
    | some s' =>
      obtain ⟨he, rfl⟩ := host_some C h
      simp only [Option.getD_some]
      refine ⟨fun i => ?_, fun g => by simp⟩
      by_cases hi : i = e.pfx
      · subst hi; simp [he]
      · simp [upd_other _ _ hi]
  | rotate r =>
    simp only [step]
    cases h : rotate C s r with
    | none => simp
    | some s' =>
      obtain ⟨_, rfl⟩ := rotate_some C h
      refine ⟨fun i => ?_, fun g => by simp⟩
      by_cases hi : i = r.pfx
      · subst hi; simp
      · simp [upd_other _ _ hi]
  | admit now a =>
    simp only [step]
    cases h : admit C skew judge now s a with
    | none => simp
    | some s' =>
      obtain ⟨_, rfl⟩ := (admit_some C).mp h
      refine ⟨fun i => ?_, fun g => ?_⟩
      · by_cases hi : i = a.signer
        · subst hi; simp [State.append]
        · simp [State.append, upd_other _ _ hi]
      · by_cases hg : g = a.gid
        · subst hg; simp [State.append]
        · simp [State.append, upd_other _ _ hg]

theorem steps_prefix {skew : Nat} {judge : Judge} {s s' : State}
    (h : Steps C skew judge s s') :
    (∀ i, s.kel i <+: s'.kel i) ∧ (∀ g, s.chain g <+: s'.chain g) := by
  induction h with
  | refl => exact ⟨fun _ => List.prefix_refl _, fun _ => List.prefix_refl _⟩
  | tail op _ ih =>
    exact ⟨fun i => ih.1 i |>.trans ((step_prefix C skew judge _ op).1 i),
           fun g => ih.2 g |>.trans ((step_prefix C skew judge _ op).2 g)⟩

theorem steps_trans {skew : Nat} {judge : Judge} {s t u : State}
    (h1 : Steps C skew judge s t) (h2 : Steps C skew judge t u) :
    Steps C skew judge s u := by
  induction h2 with
  | refl => exact h1
  | tail op _ ih => exact .tail op ih

/-- The invariant of reachable states. -/
structure Inv (skew : Nat) (s : State) : Prop where
  kel_line : ∀ i, KelLine C (s.kel i)
  chain_line : ∀ g, ChainLine C (s.chain g)
  chain_gid : ∀ g, ∀ a ∈ s.chain g, a.gid = g
  chain_in_kel : ∀ g, ∀ a ∈ s.chain g, Event.ixn a ∈ s.kel a.signer
  /-- Admins are members, a group with members has an admin, and approvals
      come from present signers. -/
  sound : ∀ g, Sound (group C skew (s.chain g))
  /-- Every member has a hosted KEL. -/
  hosted : ∀ g, ∀ x ∈ (group C skew (s.chain g)).members, s.kel x ≠ []
  /-- A proposal's id is the digest of an action of the chain. -/
  ids : ∀ g, ∀ p ∈ (group C skew (s.chain g)).proposals,
    ∃ b ∈ s.chain g, p.id = idOf C b
  /-- No two open proposals have the same id. -/
  ids_nodup : ∀ g, ((group C skew (s.chain g)).proposals.map Proposal.id).Nodup
  /-- Every approval is an admitted approve action of that signer. -/
  approvals : ∀ g, ∀ p ∈ (group C skew (s.chain g)).proposals, ∀ x ∈ p.approvals,
    ∃ b ∈ s.chain g, b.signer = x ∧ b.payload = .approve p.id
  /-- The group's time is that of its last action. -/
  last : ∀ g, ∀ a, (s.chain g).getLast? = some a → (group C skew (s.chain g)).last = a.time
  /-- Time never goes backwards along a chain. -/
  times : ∀ g, (s.chain g).Pairwise fun a b => a.time ≤ b.time

theorem inv_empty (skew : Nat) : Inv C skew State.empty where
  kel_line _ := .nil
  chain_line _ := .nil
  chain_gid _ _ h := by cases h
  chain_in_kel _ _ h := by cases h
  sound _ := sound_none
  hosted _ _ h := by cases h
  ids _ _ h := by cases h
  ids_nodup _ := .nil
  approvals _ _ h := by cases h
  last _ _ h := by cases h
  times _ := .nil

theorem chain_digest_inj : ∀ x y : Action, C.digest (.ixn x) = C.digest (.ixn y) → x = y := by
  intro x y h; have := C.digest_inj _ _ h; cases this; rfl

theorem inv_admit {skew : Nat} {judge : Judge} {now : Nat} {s : State} {a : Action}
    (hi : Inv C skew s) (h : Admissible C skew judge now s a) :
    Inv C skew (s.append a) := by
  have htip := h.2.1
  have hhead := h.2.2.1
  obtain ⟨hlast, _, _, hmember, hrules, _⟩ := admissible_rules C h
  have hkel : KelLine C (s.kel a.signer ++ [.ixn a]) := by
    obtain ⟨e, he, hd⟩ := tip_some C htip
    exact .snoc _ e _ (hi.kel_line _) he trivial (by simp [Event.p, hd])
  have hchain : ChainLine C (s.chain a.gid ++ [a]) := by
    by_cases hg : a.payload.isGenesis = true
    · have hnil := admissible_genesis C h hg
      rw [hnil] at hhead ⊢
      exact .one a hg (by rw [← hhead]; rfl)
    · have hm := hmember.resolve_left hg
      have hm' := (later_advance _ a.time).members _ hm
      cases hl : (s.chain a.gid).getLast? with
      | none => simp at hl; exact absurd hl (member_of_nonempty_chain C hm')
      | some z =>
        refine .snoc _ z _ (hi.chain_line _) hl (by simpa using hg) ?_
        simp [head, hl] at hhead; exact hhead.symm
  have newSound : Sound (group C skew (s.chain a.gid ++ [a])) := by
    rw [group_append]; exact step_sound (hi.sound _) hrules
  have signer_hosted : s.kel a.signer ≠ [] := by
    intro hn
    rw [hn] at htip
    cases htip
  have hhosted : ∀ x ∈ (group C skew (s.chain a.gid ++ [a])).members, s.kel x ≠ [] := by
    intro x hx
    rw [group_append] at hx
    rcases step_members hx with hx | hx | ⟨_, rfl⟩
    · exact hi.hosted _ x hx
    · simp [membershipOk, hx] at hrules
      simpa [_root_.KelGroups.Sovereign.hosted] using hrules.2
    · exact signer_hosted
  have other : ∀ g, g ≠ a.gid → (s.append a).chain g = s.chain g := fun g hg => by
    simp [State.append, upd_other _ _ hg]
  have self : (s.append a).chain a.gid = s.chain a.gid ++ [a] := by
    simp [State.append]
  have grows : ∀ x, s.kel x ≠ [] → (s.append a).kel x ≠ [] := by
    intro x hx
    by_cases hxa : x = a.signer
    · subst hxa; simp [State.append]
    · simpa [State.append, upd_other _ _ hxa] using hx
  have fresh : a ∉ s.chain a.gid := by
    intro ha
    cases hl : (s.chain a.gid).getLast? with
    | none => simp at hl; rw [hl] at ha; cases ha
    | some z =>
      have hh := hhead
      simp [head, hl] at hh
      exact (Line.props (chain_digest_inj C) (hi.chain_line _)).2.2 z hl a ha hh.symm
  have newIds :
      ((group C skew (s.chain a.gid ++ [a])).proposals.map Proposal.id).Nodup := by
    rw [group_append]
    refine (step_ids _ _ _ _).nodup (List.nodup_append.mpr
      ⟨hi.ids_nodup _, by simp, fun x hx y hy e => ?_⟩)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, eb⟩ := hi.ids _ p hp
    have : a = b := chain_digest_inj C a b
      (by simp at hy; rw [hy] at e; exact e.symm.trans eb)
    exact fresh (this ▸ hb)
  refine ⟨fun i => ?_, fun g => ?_, fun g b hb => ?_, fun g b hb => ?_, fun g => ?_,
    fun g x hx => ?_, fun g p hp => ?_, fun g => ?_, fun g p hp x hx => ?_,
    fun g b hb => ?_, fun g => ?_⟩
  · by_cases hi' : i = a.signer
    · subst hi'; simpa [State.append] using hkel
    · simpa [State.append, upd_other _ _ hi'] using hi.kel_line i
  · by_cases hg : g = a.gid
    · subst hg; rw [self]; exact hchain
    · rw [other g hg]; exact hi.chain_line g
  · by_cases hg : g = a.gid
    · subst hg; rw [self] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hi.chain_gid _ b hb
      · simp at hb; subst hb; rfl
    · rw [other g hg] at hb; exact hi.chain_gid g b hb
  · have hin : b ∈ s.chain g ∨ (g = a.gid ∧ b = a) := by
      by_cases hg : g = a.gid
      · subst hg; rw [self] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact .inl hb
        · simp at hb; exact .inr ⟨rfl, hb⟩
      · rw [other g hg] at hb; exact .inl hb
    by_cases hs : b.signer = a.signer
    · simp only [State.append, hs, upd_same, List.mem_append]
      rcases hin with hin | ⟨_, rfl⟩
      · exact .inl (hs ▸ hi.chain_in_kel g b hin)
      · simp
    · simp only [State.append, upd_other _ _ hs]
      rcases hin with hin | ⟨_, rfl⟩
      · exact hi.chain_in_kel g b hin
      · exact absurd rfl hs
  · by_cases hg : g = a.gid
    · subst hg; rw [self]; exact newSound
    · rw [other g hg]; exact hi.sound g
  · by_cases hg : g = a.gid
    · subst hg; rw [self] at hx; exact grows x (hhosted x hx)
    · rw [other g hg] at hx; exact grows x (hi.hosted g x hx)
  · by_cases hg : g = a.gid
    · subst hg
      rw [self, group_append] at hp
      rw [self]
      rcases step_proposals hp with ⟨q, hq, hid, _⟩ | ⟨hid, _⟩
      · obtain ⟨b, hb, e⟩ := hi.ids _ q hq
        exact ⟨b, List.mem_append_left _ hb, hid.trans e⟩
      · exact ⟨a, by simp, hid⟩
    · rw [other g hg] at hp ⊢; exact hi.ids g p hp
  · by_cases hg : g = a.gid
    · subst hg; rw [self]; exact newIds
    · rw [other g hg]; exact hi.ids_nodup g
  · by_cases hg : g = a.gid
    · subst hg
      rw [self, group_append] at hp
      rw [self]
      rcases step_proposals hp with ⟨q, hq, hid, _, happ⟩ | ⟨_, hnone⟩
      · rcases happ x hx with hx | ⟨hx, hpay⟩
        · obtain ⟨b, hb, e1, e2⟩ := hi.approvals _ q hq x hx
          exact ⟨b, List.mem_append_left _ hb, e1, by rw [e2, hid]⟩
        · exact ⟨a, by simp, hx.symm, hpay⟩
      · rw [hnone] at hx; cases hx
    · rw [other g hg] at hp ⊢; exact hi.approvals g p hp x hx
  · by_cases hg : g = a.gid
    · subst hg
      rw [self] at hb ⊢
      simp at hb; subst hb
      rw [group_append, step_group]
    · rw [other g hg] at hb ⊢; exact hi.last g b hb
  · by_cases hg : g = a.gid
    · subst hg
      rw [self, List.pairwise_append]
      refine ⟨hi.times _, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      simp at hy; subst hy
      cases hl : (s.chain y.gid).getLast? with
      | none => simp at hl; rw [hl] at hx; cases hx
      | some z =>
        have hz : z.time ≤ y.time := hi.last _ z hl ▸ hlast
        obtain ⟨pre, e⟩ := List.getLast?_eq_some_iff.mp hl
        have ht := hi.times y.gid
        rw [e, List.pairwise_append] at ht
        rw [e] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact Nat.le_trans (ht.2.2 x hx z (by simp)) hz
        · simp at hx; subst hx; exact hz
    · rw [other g hg]; exact hi.times g

theorem inv_step {skew : Nat} {judge : Judge} {s : State} (hi : Inv C skew s) (op : Op) :
    Inv C skew (step C skew judge s op) := by
  have hostLike : ∀ (i : Ident) (kel : List Event), KelLine C kel → s.kel i <+: kel →
      Inv C skew { s with kel := upd s.kel i kel } := by
    intro i kel hline hpre
    have kept : ∀ x, ∀ e ∈ s.kel x, e ∈ upd s.kel i kel x := by
      intro x e he
      by_cases hx : x = i
      · subst hx; rw [upd_same]; exact hpre.subset he
      · rw [upd_other _ _ hx]; exact he
    refine ⟨fun j => ?_, hi.chain_line, hi.chain_gid,
      fun g b hb => kept _ _ (hi.chain_in_kel g b hb), hi.sound, fun g x hx hn => ?_,
      hi.ids, hi.ids_nodup, hi.approvals, hi.last, hi.times⟩
    · by_cases hj : j = i
      · subst hj; simpa using hline
      · simpa [upd_other _ _ hj] using hi.kel_line j
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hi.hosted g x hx)
      have := kept x e he
      rw [show upd s.kel i kel x = [] from hn] at this
      cases this
  cases op with
  | host e =>
    simp only [step]
    cases h : host C s e with
    | none => exact hi
    | some s' =>
      obtain ⟨he, rfl⟩ := host_some C h
      exact hostLike _ _ (.one _ trivial rfl) (he ▸ List.nil_prefix)
  | rotate r =>
    simp only [step]
    cases h : rotate C s r with
    | none => exact hi
    | some s' =>
      obtain ⟨ht, rfl⟩ := rotate_some C h
      obtain ⟨e, he, hd⟩ := tip_some C ht
      exact hostLike _ _
        (.snoc _ e _ (hi.kel_line _) he trivial (by simp [Event.p, hd]))
        (List.prefix_append _ _)
  | admit now a =>
    simp only [step]
    cases h : admit C skew judge now s a with
    | none => exact hi
    | some s' =>
      obtain ⟨ha, rfl⟩ := (admit_some C).mp h
      exact inv_admit C hi ha

theorem inv_steps {skew : Nat} {judge : Judge} {s s' : State} (hi : Inv C skew s)
    (h : Steps C skew judge s s') : Inv C skew s' := by
  induction h with
  | refl => exact hi
  | tail op _ ih => exact inv_step C ih op

theorem inv_reachable {skew : Nat} {judge : Judge} {s : State}
    (h : Reachable C skew judge s) : Inv C skew s :=
  inv_steps C (inv_empty C skew) h


end KelGroups.Sovereign
