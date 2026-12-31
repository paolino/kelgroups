/-
  KelGroups.Sovereign.CheckpointAlways — a checkpoint can always be made.

  Whatever was recorded of a group, in whatever order, there is a history the
  rules allow that has the same actions and is cut as a checkpoint is; and what
  it has less of anybody are only changes of key, which are told after it
  (`can_be_cut`).
-/
import KelGroups.Sovereign.CheckpointCut

namespace KelGroups.Sovereign

open KERI.Crypto

section
variable {C : Assumptions} {skew : Nat} {judge : Judge}

/-- What a step does to the histories of identities. -/
theorem step_kel (s : State) (op : Op) :
    step C skew judge s op = s ∨
    (∃ e, s.kel e.pfx = [] ∧ C.icpOk e = true ∧ op = .host e ∧
      step C skew judge s op = { s with kel := upd s.kel e.pfx [.icp e] }) ∨
    (∃ r, tip C (s.kel r.pfx) = some r.p ∧ C.rotOk (s.kel r.pfx) r = true ∧ op = .rotate r ∧
      step C skew judge s op = { s with kel := upd s.kel r.pfx (s.kel r.pfx ++ [.rot r]) }) ∨
    (∃ now a, Admissible C skew judge now s a ∧ op = .admit now a ∧
      step C skew judge s op = s.append a) := by
  cases op with
  | host e =>
    by_cases h : ((s.kel e.pfx).isEmpty && C.icpOk e) = true
    · refine .inr (.inl ⟨e, ?_, ?_, rfl, ?_⟩)
      · exact List.isEmpty_iff.mp (Bool.and_eq_true _ _ ▸ h).1
      · exact (Bool.and_eq_true _ _ ▸ h).2
      · simp only [step, host, if_pos h, Option.getD_some]
    · exact .inl (by simp only [step, host, if_neg h, Option.getD_none])
  | rotate r =>
    by_cases h : (C.rotOk (s.kel r.pfx) r && tip C (s.kel r.pfx) == some r.p) = true
    · have h' := Bool.and_eq_true _ _ ▸ h
      exact .inr (.inr (.inl ⟨r, eq_of_beq h'.2, h'.1, rfl, by
        simp only [step, rotate, if_pos h, Option.getD_some]⟩))
    · exact .inl (by simp only [step, rotate, if_neg h, Option.getD_none])
  | admit now a =>
    by_cases h : Admissible C skew judge now s a
    · exact .inr (.inr (.inr ⟨now, a, h, rfl, by
        simp only [step, admit, if_pos h, Option.getD_some]⟩))
    · exact .inl (by simp only [step, admit, if_neg h, Option.getD_none])

/-- An action in somebody's history is one of its group. -/
theorem in_its_chain {s : State} (h : Reachable C skew judge s) :
    ∀ i a, Event.ixn a ∈ s.kel i → a ∈ s.chain a.gid := by
  induction h with
  | refl => intro i a h; cases h
  | tail op _ ih =>
    rename_i t _
    rcases step_kel (C := C) (skew := skew) (judge := judge) t op with
      e | ⟨e, _, _, _, h⟩ | ⟨r, _, _, _, h⟩ | ⟨now, b, _, _, h⟩
    · rw [e]; exact ih
    · rw [h]; intro i a ha
      by_cases hi : i = e.pfx
      · subst hi; simp at ha
      · simp only [upd_other _ _ hi] at ha; exact ih i a ha
    · rw [h]; intro i a ha
      by_cases hi : i = r.pfx
      · subst hi; simp at ha; exact ih _ a ha
      · simp only [upd_other _ _ hi] at ha; exact ih i a ha
    · rw [h]; intro i a ha
      have old : ∀ i, Event.ixn a ∈ t.kel i → a ∈ (t.append b).chain a.gid := by
        intro i hin
        have := ih i a hin
        simp only [State.append, upd]
        split
        · rename_i e; rw [← e]; exact List.mem_append_left _ this
        · exact this
      by_cases hi : i = b.signer
      · subst hi
        simp only [State.append, upd_same, List.mem_append, List.mem_singleton,
          Event.ixn.injEq] at ha
        rcases ha with ha | rfl
        · exact old _ ha
        · simp [State.append]
      · simp only [State.append, upd_other _ _ hi] at ha; exact old i ha

theorem snoc_split {α : Type} {l pre post : List α} {z r : α} (h : l ++ [z] = pre ++ r :: post) :
    (post = [] ∧ pre = l ∧ z = r) ∨ ∃ post', post = post' ++ [z] ∧ l = pre ++ r :: post' := by
  rcases List.eq_nil_or_concat post with rfl | ⟨p, w, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl, this.1.symm, by simpa using this.2⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    have := List.append_inj' h rfl
    refine .inr ⟨p, ?_, this.1⟩
    rw [List.concat_eq_append]; simp only [List.cons.injEq, and_true] at this; rw [this.2]

/-- Every change of keys in a history was good where it is. -/
theorem good_changes {s : State} (h : Reachable C skew judge s) :
    ∀ i pre r post, s.kel i = pre ++ .rot r :: post →
      r.pfx = i ∧ C.rotOk pre r = true ∧ tip C pre = some r.p := by
  induction h with
  | refl => intro i pre r post h; simp [State.empty] at h
  | tail op _ ih =>
    rename_i t _
    rcases step_kel (C := C) (skew := skew) (judge := judge) t op with
      e | ⟨e, _, _, _, h⟩ | ⟨q, h1, h2, _, h⟩ | ⟨now, b, _, _, h⟩
    · rw [e]; exact ih
    · rw [h]; intro i pre r post hk
      by_cases hi : i = e.pfx
      · subst hi; simp only [upd_same] at hk
        have := congrArg (fun l : List Event => Event.rot r ∈ l) hk
        simp at this
      · simp only [upd_other _ _ hi] at hk; exact ih i pre r post hk
    · rw [h]; intro i pre r post hk
      by_cases hi : i = q.pfx
      · subst hi; simp only [upd_same] at hk
        rcases snoc_split hk with ⟨_, rfl, e⟩ | ⟨p', _, e⟩
        · cases e; exact ⟨rfl, h2, h1⟩
        · exact ih _ pre r p' e
      · simp only [upd_other _ _ hi] at hk; exact ih i pre r post hk
    · rw [h]; intro i pre r post hk
      by_cases hi : i = b.signer
      · subst hi; simp only [State.append, upd_same] at hk
        rcases snoc_split hk with ⟨_, _, e⟩ | ⟨p', _, e⟩
        · cases e
        · exact ih _ pre r p' e
      · simp only [State.append, upd_other _ _ hi] at hk; exact ih i pre r post hk

/-- Changes of key can be told later, all together. -/
theorem catch_up {s : State} (hs : Reachable C skew judge s) {x : Ident} :
    ∀ (rs : List Rotation) {t : State}, Reachable C skew judge t →
      s.kel x = t.kel x ++ rs.map Event.rot →
      Reachable C skew judge { t with kel := upd t.kel x (s.kel x) } := by
  intro rs
  induction rs with
  | nil =>
    intro t ht h
    have : upd t.kel x (s.kel x) = t.kel := by
      funext i; by_cases hi : i = x
      · subst hi; simp at h; simp [h]
      · simp [upd_other _ _ hi]
    rw [this]; exact ht
  | cons r rs ih =>
    intro t ht h
    obtain ⟨hp, ho, htip⟩ := good_changes hs x (t.kel x) r (rs.map .rot) (by simpa using h)
    subst hp
    have one : step C skew judge t (.rotate r) =
        { t with kel := upd t.kel r.pfx (t.kel r.pfx ++ [.rot r]) } := by
      simp [step, rotate, ho, htip]
    have := ih (t := step C skew judge t (.rotate r)) (ht.tail _) (by rw [one]; simpa using h)
    rw [one] at this
    simp only [] at this
    have again : upd (upd t.kel r.pfx (t.kel r.pfx ++ [.rot r])) r.pfx (s.kel r.pfx)
        = upd t.kel r.pfx (s.kel r.pfx) := by
      funext j; unfold upd; split <;> rfl
    rwa [again] at this

/-- Of who never took part there is their first event, and changes of key. -/
theorem never_acted {s : State} (hs : Reachable C skew judge s) {gid : GroupId} {x : Ident}
    (hh : home (s.kel x) = some gid) (hn : ¬ tookPart (s.chain gid) x) :
    ∃ (e : Inception) (rs : List Rotation), s.kel x = .icp e :: rs.map Event.rot ∧ C.icpOk e = true ∧ e.pfx = x ∧ e.home = gid := by
  have hne : s.kel x ≠ [] := by intro e; rw [e] at hh; cases hh
  obtain ⟨e, rest, hk, ho, hp⟩ := starts_well hs x hne
  have he : e.home = gid := by rw [hk] at hh; exact Option.some.inj hh
  have line := (inv_reachable C hs).kel_line x
  have rots : ∀ ev ∈ rest, ∃ r, ev = Event.rot r := by
    intro ev hev
    cases ev with
    | rot r => exact ⟨r, rfl⟩
    | ixn a =>
      exfalso
      have hin : Event.ixn a ∈ s.kel x := by rw [hk]; exact List.mem_cons_of_mem _ hev
      have hsig := signer_of hs x a hin
      have hc := in_its_chain hs x a hin
      have := (inv_reachable C hs).signers _ a hc
      rw [hsig, hh] at this
      exact hn ⟨a, by rw [Option.some.inj this]; exact hc, .inl hsig⟩
    | icp i =>
      exfalso
      obtain ⟨q, r, h1, h2⟩ := kel_up_to line (.icp i) (by rw [hk]; exact List.mem_cons_of_mem _ hev)
      have := only_icp (i := i) h2 (by simp)
      rw [this, hk] at h1
      have h1 : Event.icp e = .icp i := by simpa using congrArg List.head? h1
      have nd := (Line.props C.digest_inj line).1
      rw [hk, h1] at nd
      exact (List.nodup_cons.mp nd).1 hev
  have : ∃ rs : List Rotation, rest = rs.map Event.rot := by
    clear hk hh hn line
    induction rest with
    | nil => exact ⟨[], rfl⟩
    | cons ev rest ih =>
      obtain ⟨r, rfl⟩ := rots _ (List.mem_cons_self ..)
      obtain ⟨rs, rfl⟩ := ih fun ev h => rots ev (List.mem_cons_of_mem _ h)
      exact ⟨r :: rs, rfl⟩
  obtain ⟨rs, rfl⟩ := this
  exact ⟨e, rs, hk, ho, hp, he⟩

/-- `t` is `s` cut at the last action of the group: it has this group alone, and
    lacks of who took part only changes of key. -/
structure CutOf (s t : State) (gid : GroupId) : Prop where
  chain : t.chain gid = s.chain gid
  cut : Cut t gid
  alone : ∀ x, t.kel x ≠ [] → home (t.kel x) = some gid
  rest : ∀ x, home (t.kel x) = some gid → ∃ rs : List Rotation,
    s.kel x = t.kel x ++ rs.map Event.rot

theorem tookPart_snoc {chain : List Action} {a : Action} {x : Ident} :
    tookPart (chain ++ [a]) x ↔ tookPart chain x ∨ a.signer = x ∨ a.payload = .add x := by
  constructor
  · rintro ⟨b, hb, h⟩
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl ⟨b, hb, h⟩
    · simp at hb; subst hb; exact .inr h
  · rintro (⟨b, hb, h⟩ | h)
    · exact ⟨b, List.mem_append_left _ hb, h⟩
    · exact ⟨a, by simp, h⟩

theorem home_grows {l : List Event} {more : List Event} {gid : GroupId} (h : home l = some gid) :
    home (l ++ more) = some gid := by
  cases l with
  | nil => cases h
  | cons x xs => cases x <;> first | exact h | cases h

/-- Whoever is made for the group in `s` can be brought into `t`, first event or
    whole history. -/
theorem bring {s t : State} (hs : Reachable C skew judge s) (ht : Reachable C skew judge t)
    {gid : GroupId} (c : CutOf s t gid) {x : Ident} (hx : home (s.kel x) = some gid) :
    Reachable C skew judge { t with kel := upd t.kel x (s.kel x) } ∧
    (t.kel x = [] → ∃ (e : Inception) (rs : List Rotation), s.kel x = .icp e :: rs.map Event.rot ∧ e.home = gid ∧
      Reachable C skew judge { t with kel := upd t.kel x [.icp e] }) := by
  by_cases h0 : t.kel x = []
  · have hn : ¬ tookPart (s.chain gid) x := by
      rw [← c.chain, ← c.cut.who, h0]; intro h; cases h
    obtain ⟨e, rs, hk, ho, hp, hh⟩ := never_acted hs hx hn
    subst hp
    have one : step C skew judge t (.host e) = { t with kel := upd t.kel e.pfx [.icp e] } := by
      simp [step, host, h0, ho]
    have r1 : Reachable C skew judge { t with kel := upd t.kel e.pfx [.icp e] } :=
      one ▸ ht.tail (.host e)
    refine ⟨?_, fun _ => ⟨e, rs, hk, hh, r1⟩⟩
    have := catch_up hs rs r1 (x := e.pfx) (by simp [hk])
    have again : upd (upd t.kel e.pfx [.icp e]) e.pfx (s.kel e.pfx)
        = upd t.kel e.pfx (s.kel e.pfx) := by
      funext j; unfold upd; split <;> rfl
    simpa only [again] using this
  · obtain ⟨rs, h⟩ := c.rest x (c.alone x h0)
    exact ⟨catch_up hs rs ht h, fun h => absurd h h0⟩

/-- The rules look at who is hosted only for whom an action adds. -/
theorem groupOk_ours {ours ours' : Ident → Bool} {now : Nat} {chain : List Action} {g : Group}
    {a : Action} (h : ∀ y, a.payload = .add y → ours y = ours' y) :
    groupOk skew ours judge now chain g a = groupOk skew ours' judge now chain g a := by
  simp only [groupOk]
  congr 2
  unfold membershipOk
  cases hp : a.payload <;> simp only
  rw [h _ hp]

/-- Whatever was recorded of a group, it can be cut: a history that the rules
    allow has the same actions, and lacks of who took part only changes of key. -/
theorem can_be_cut {s : State} (hs : Reachable C skew judge s) (gid : GroupId) :
    ∃ t, Reachable C skew judge t ∧ CutOf s t gid := by
  induction hs with
  | refl =>
    refine ⟨State.empty, .refl _, rfl, ⟨fun x => ?_, fun x h => by cases h⟩,
      fun x h => absurd rfl h, fun x h => by cases h⟩
    constructor
    · intro h; cases h
    · rintro ⟨a, ha, _⟩; cases ha
  | tail op hs ih =>
    rename_i s
    obtain ⟨t, ht, c⟩ := ih
    -- who took part has a history
    have there : ∀ x, home (t.kel x) = some gid → s.kel x ≠ [] := by
      intro x hx h
      obtain ⟨rs, hr⟩ := c.rest x hx
      rw [h] at hr
      have := (List.append_eq_nil_iff.mp hr.symm).1
      rw [this] at hx; cases hx
    rcases step_kel (C := C) (skew := skew) (judge := judge) s op with
      e | ⟨e, h0, _, _, h⟩ | ⟨r, _, _, _, h⟩ | ⟨now, a, adm, _, h⟩
    · rw [e]; exact ⟨t, ht, c⟩
    · rw [h]
      refine ⟨t, ht, c.chain, c.cut, c.alone, fun x hx => ?_⟩
      have : x ≠ e.pfx := by rintro rfl; exact there _ hx h0
      simp only [upd_other _ _ this]; exact c.rest x hx
    · rw [h]
      refine ⟨t, ht, c.chain, c.cut, c.alone, fun x hx => ?_⟩
      obtain ⟨rs, hr⟩ := c.rest x hx
      by_cases hi : x = r.pfx
      · subst hi; exact ⟨rs ++ [r], by simp [hr]⟩
      · simp only [upd_other _ _ hi]; exact ⟨rs, hr⟩
    · rw [h]
      have hsg := signer_home C (inv_reachable C hs) adm
      by_cases hg : a.gid = gid
      · subst hg
        -- the signer with all their history
        obtain ⟨r1, _⟩ := bring hs ht c hsg
        -- and whoever is added with their first event at least
        have added : ∀ y, a.payload = .add y → home (s.kel y) = some a.gid := by
          intro y hy
          have := (admissible_rules C adm).2.2.2.2.1
          simp only [membershipOk, hy, madeFor, Bool.and_eq_true, beq_iff_eq] at this
          exact this.2
        obtain ⟨t', rt', hch, hsig, hadd, hold⟩ : ∃ t' : State, Reachable C skew judge t' ∧
            t'.chain = t.chain ∧ t'.kel a.signer = s.kel a.signer ∧
            (∀ y, a.payload = .add y → home (t'.kel y) = some a.gid) ∧
            (∀ z, z ≠ a.signer → t'.kel z = t.kel z ∨ (a.payload = .add z ∧
              ∃ (e : Inception) (rs : List Rotation), t'.kel z = [.icp e] ∧ s.kel z = .icp e :: rs.map Event.rot)) := by
          by_cases hy : ∃ y, a.payload = .add y ∧ y ≠ a.signer ∧ t.kel y = []
          · obtain ⟨y, hy, hne, h0⟩ := hy
            obtain ⟨e, rs, hk, hh, r2⟩ := (bring hs ht c (added y hy)).2 h0
            -- first the one added, then the signer
            have hsk : ({ t with kel := upd t.kel y [.icp e] } : State).kel a.signer
                = t.kel a.signer := by simp [upd_other _ _ (Ne.symm hne)]
            have r3 : Reachable C skew judge
                { t with kel := upd (upd t.kel y [.icp e]) a.signer (s.kel a.signer) } := by
              by_cases s0 : t.kel a.signer = []
              · -- the signer's own first event
                have hn : ¬ tookPart (s.chain a.gid) a.signer := by
                  rw [← c.chain, ← c.cut.who, s0]; intro h; cases h
                obtain ⟨e', rs', hk', ho', hp', _⟩ := never_acted hs hsg hn
                have one : step C skew judge { t with kel := upd t.kel y [.icp e] } (.host e') =
                    { t with kel := upd (upd t.kel y [.icp e]) a.signer [.icp e'] } := by
                  have e0 : upd t.kel y [.icp e] a.signer = [] := hsk.trans s0
                  simp [step, host, hp', e0, ho']
                have := catch_up hs rs' (one ▸ r2.tail (.host e')) (x := a.signer) (by simp only [upd_same, hk']; rfl)
                have again : upd (upd (upd t.kel y [.icp e]) a.signer [.icp e']) a.signer
                    (s.kel a.signer) = upd (upd t.kel y [.icp e]) a.signer (s.kel a.signer) := by
                  funext j; unfold upd; split <;> rfl
                simpa only [again] using this
              · obtain ⟨rs', hr'⟩ := c.rest _ (c.alone _ s0)
                exact catch_up hs rs' r2 (by rw [hsk]; exact hr')
            refine ⟨_, r3, rfl, by simp, ?_, ?_⟩
            · intro y' hy'
              rw [hy] at hy'; cases hy'
              simp [upd_other _ _ hne, home, hh]
            · intro z hz
              by_cases hzy : z = y
              · subst hzy
                exact .inr ⟨hy, e, rs, by simp [upd_other _ _ hz], hk⟩
              · exact .inl (by simp [upd_other _ _ hz, upd_other _ _ hzy])
          · refine ⟨_, r1, rfl, by simp, ?_, fun z hz => .inl (by simp [upd_other _ _ hz])⟩
            intro y hp
            by_cases hne : y = a.signer
            · subst hne; simpa using hsg
            · simp only [upd_other _ _ hne]
              exact c.alone y fun h0 => hy ⟨y, hp, hne, h0⟩
        -- there the action is admitted
        have hcg : t'.chain a.gid = s.chain a.gid := by rw [hch, c.chain]
        have adm' : Admissible C skew judge now t' a := by
          obtain ⟨h1, h2, h3, h4, h5⟩ := adm
          refine ⟨h1, by rw [hsig]; exact h2, by rw [hcg]; exact h3, ?_, ?_⟩
          · intro hgen; rw [hcg, hsig]; exact h4 hgen
          · rw [hcg, ← groupOk_ours (ours := madeFor s a.gid)]
            · exact h5
            · intro y hy; simp [madeFor, added y hy, hadd y hy]
        refine ⟨t'.append a, ?_, ?_⟩
        · have : step C skew judge t' (.admit now a) = t'.append a := by
            simp [step, admit, if_pos adm']
          exact this ▸ rt'.tail (.admit now a)
        have hneS : s.kel a.signer ≠ [] := by intro e; rw [e] at hsg; cases hsg
        have kelS : (t'.append a).kel a.signer = s.kel a.signer ++ [.ixn a] := by
          simp [State.append, hsig]
        have kelO : ∀ z, z ≠ a.signer → (t'.append a).kel z = t'.kel z := by
          intro z hz; simp [State.append, upd_other _ _ hz]
        have homeO : ∀ z, z ≠ a.signer → (home (t'.kel z) = some a.gid ↔
            home (t.kel z) = some a.gid ∨ a.payload = .add z) := by
          intro z hz
          constructor
          · intro hh
            rcases hold z hz with e | ⟨e, _⟩
            · exact .inl (e ▸ hh)
            · exact .inr e
          · rintro (hh | hh)
            · rcases hold z hz with e | ⟨e, _⟩
              · rw [e]; exact hh
              · exact hadd z e
            · exact hadd z hh
        refine ⟨by simp [State.append, hcg], ⟨fun x => ?_, fun x hx ev hev => ?_⟩, fun x hx => ?_,
          fun x hx => ?_⟩
        · have : (t'.append a).chain a.gid = t.chain a.gid ++ [a] := by simp [State.append, hch]
          rw [this, tookPart_snoc]
          by_cases hz : x = a.signer
          · subst hz
            rw [kelS]
            exact ⟨fun _ => .inr (.inl rfl), fun _ => home_grows hsg⟩
          · rw [kelO x hz, homeO x hz, c.cut.who]
            constructor
            · rintro (h | h)
              · exact .inl h
              · exact .inr (.inr h)
            · rintro (h | h | h)
              · exact .inl h
              · exact absurd h.symm hz
              · exact .inr h
        · by_cases hz : x = a.signer
          · subst hz
            rw [kelS] at hev; simp at hev; subst hev
            exact .inl ⟨a, by simp [State.append], rfl⟩
          · rw [kelO x hz] at hx hev
            rcases hold x hz with e | ⟨_, e, rs, e1, _⟩
            · rw [e] at hx hev
              rcases c.cut.last x hx ev hev with ⟨b, hb, he⟩ | h
              · exact .inl ⟨b, by simp [State.append, hch, hb], he⟩
              · exact .inr h
            · rw [e1] at hev; simp at hev; exact .inr ⟨e, hev.symm⟩
        · by_cases hz : x = a.signer
          · subst hz; rw [kelS]; exact home_grows hsg
          · rw [kelO x hz] at hx ⊢
            rcases hold x hz with e | ⟨e, _⟩
            · rw [e] at hx ⊢; exact c.alone x hx
            · exact hadd x e
        · by_cases hz : x = a.signer
          · subst hz; exact ⟨[], by rw [kelS]; simp [State.append]⟩
          · have hsx : (s.append a).kel x = s.kel x := by simp [State.append, upd_other _ _ hz]
            rw [kelO x hz] at hx ⊢
            rw [hsx]
            rcases hold x hz with e | ⟨_, e, rs, e1, e2⟩
            · rw [e] at hx ⊢; exact c.rest x hx
            · exact ⟨rs, by rw [e1, e2]; rfl⟩
      · -- an action of another group
        refine ⟨t, ht, by simp [State.append, upd_other _ _ (Ne.symm hg), c.chain], c.cut, c.alone,
          fun x hx => ?_⟩
        have hne : x ≠ a.signer := by
          rintro rfl
          obtain ⟨rs, hr⟩ := c.rest _ hx
          have := home_grows (more := rs.map Event.rot) hx
          rw [← hr, hsg] at this
          exact hg (Option.some.inj this)
        have : (s.append a).kel x = s.kel x := by simp [State.append, upd_other _ _ hne]
        rw [this]; exact c.rest x hx

end

end KelGroups.Sovereign
