/-
  KelGroups.Sovereign.Promises — what a member can count on: no surprise, a
  return is counted, nobody lapses early, leaving works, the application has no
  say over membership, and time never goes back.
-/
import KelGroups.Sovereign.Majority
import KelGroups.Sovereign.NeverStalls

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions) {skew : Nat} {judge : Judge} {now : Nat}

/-! ## No surprise -/

/-- A vote takes effect only with a majority of all admins at that moment, or
    at a deadline set by a recorded action at least `wait` earlier, with a
    majority of those present after every recorded action in between. -/
theorem no_surprise (skew : Nat) (chain : List Action) (t : Nat) :
    Decides (Fallen (group C skew chain) t) (group C skew chain)
      (advance (group C skew chain) t).1 ∧
    ∀ p, Fallen (group C skew chain) t p →
      ∃ pre b post, chain = pre ++ b :: post ∧
        b.time + skew + (group C skew (pre ++ [b])).config.wait ≤ t ∧
        ∀ l r, post = l ++ r →
          ∃ q ∈ (group C skew (pre ++ b :: l)).proposals,
            q.id = p.id ∧ q.mutation = p.mutation ∧
            passesPresent (group C skew (pre ++ b :: l)) q = true := by
  refine ⟨advance_decides _ t, fun p ⟨q, hq, hid, hmu, d, hd, hle⟩ => ?_⟩
  obtain ⟨pre, b, post, hc, hdl, since⟩ :=
    deadline_was_approved C skew chain q hq d hd
  refine ⟨pre, b, post, hc, hdl ▸ hle, fun l r hlr => ?_⟩
  obtain ⟨q', hq', i, m, passes⟩ := since l r hlr
  exact ⟨q', hq', i.trans hid, m.trans hmu, passes⟩

/-! ## A return is counted -/

theorem enact_keeps_signer {g : Group} {t : Nat} {p : Proposal} {x : Ident}
    (seen : g.seen x = t) (here : g.here x = true) :
    (enact g t p).1.seen x = t ∧ (enact g t p).1.here x = true := by
  unfold enact
  simp only
  split
  · have applied : ∀ g' : Group, g'.seen x = t → g'.here x = true →
        (p.mutation.apply g' t).seen x = t ∧
          (p.mutation.apply g' t).here x = true := by
      intro g' s h
      have promoted : ∀ y, (g'.see y t).seen x = t ∧ (g'.see y t).here x = true := by
        intro y
        refine ⟨?_, (see_here g' y x t).mpr (.inr h)⟩
        by_cases hxy : x = y
        · subst hxy; exact upd_same _ _ _
        · exact (upd_other _ _ hxy).trans s
      cases p.mutation with
      | grant y => exact promoted y
      | elect y => exact promoted y
      | remove y => exact ⟨s, h⟩
      | revoke y => exact ⟨s, h⟩
      | configure c => exact ⟨s, h⟩
      | move a k => exact ⟨s, h⟩
      | accept k => exact ⟨s, h⟩
    obtain ⟨s, h⟩ := applied
      { g with proposals := g.proposals.filter (·.id != p.id) } seen here
    refine ⟨?_, ?_⟩
    · unfold lapse; rw [(hush_keeps _ _ _).2.2.2.1]; exact s
    · unfold lapse
      rw [hush_here, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨h, Bool.not_eq_true _ ▸ fun c => ?_⟩
      have := (List.mem_filter.mp (List.contains_iff_mem.mp c)).2
      simp only [decide_eq_true_eq, cleanup] at this s
      rw [s] at this; omega
  · exact ⟨seen, here⟩

theorem enactFull_keeps_signer {t : Nat} {x : Ident} :
    ∀ (n : Nat) (acc : Group × List Happening), acc.1.seen x = t →
      acc.1.here x = true → (enactFull t n acc).1.here x = true := by
  intro n
  induction n with
  | zero => intro _ _ h; exact h
  | succ n ih =>
    intro acc seen here
    unfold enactFull
    split
    · exact here
    · rename_i p _
      have := enact_keeps_signer (p := p) seen here
      exact ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2)
        this.1 this.2

/-- A silent admin who signs is present again: after their action they are
    among the present admins, if they still are an admin. Their dropped
    approvals do not come back. -/
theorem return_restores (idOf : Action → Digest) (skew : Nat) (g : Group)
    (a : Action) (other : a.payload.isCome = false)
    (h : a.signer ∈ (g.step idOf skew a).group.admins) :
    a.signer ∈ (g.step idOf skew a).group.presentAdmins := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  rw [step_group idOf skew g a other]
  have seen : (direct (idOf a) (g.ready a) a).seen a.signer = a.time := by
    have ready : (g.ready a).seen a.signer = a.time := upd_same _ _ _
    unfold direct
    cases a.payload with
    | add y =>
      by_cases hy : a.signer = y
      · exact (congrArg (upd (g.ready a).seen y a.time) hy).trans (upd_same _ _ _)
      · exact (upd_other _ _ hy).trans ready
    | _ => exact ready
  have here : (direct (idOf a) (g.ready a) a).here a.signer = true := by
    have ready := ready_here g a
    unfold direct
    cases a.payload with
    | add y => exact (see_here (g.ready a) y a.signer a.time).mpr (.inr ready)
    | _ => exact ready
  exact enactFull_keeps_signer _ (cleanup _, []) seen here

/-! ## Nobody lapses early -/

/-- Every silence period in force or proposed is at least `S`. -/
def AtLeastSilence (S : Nat) (g : Group) : Prop :=
  S ≤ g.config.silence ∧
    ∀ p ∈ g.proposals, ∀ c, p.mutation = .configure c → S ≤ c.silence

theorem AtLeastSilence.later {S : Nat} {g g' : Group}
    (h : AtLeastSilence S g) (l : Later g g') : AtLeastSilence S g' := by
  refine ⟨?_, fun q hq c hc => ?_⟩
  · rcases l.config with e | ⟨p, hp, hm⟩
    · rw [e]; exact h.1
    · exact h.2 p hp _ hm
  · obtain ⟨p, hp, k⟩ := l.proposals q hq
    exact h.2 p hp c (k.mutation ▸ hc)

/-- `x` is present and was last seen no earlier than `s`. -/
def Since (x : Ident) (s : Nat) (g : Group) : Prop :=
  g.here x = true ∧ s ≤ g.seen x

theorem hush_since {g : Group} {x : Ident} {s i : Nat} {who : List Ident}
    (h : Since x s g) (out : x ∉ who) : Since x s (hush g i who).1 := by
  refine ⟨?_, by rw [(hush_keeps _ _ _).2.2.2.1]; exact h.2⟩
  rw [hush_here, h.1]
  simpa using out

theorem enact_since {g : Group} {x : Ident} {s S t i : Nat} {p : Proposal}
    (h : Since x s g) (low : AtLeastSilence S g) (hp : p ∈ g.proposals)
    (recent : t ≤ s + S) (le : s ≤ i) (due : i ≤ t) :
    Since x s (enact g i p).1 := by
  unfold enact
  simp only
  split
  · have applied : ∀ g' : Group, Since x s g' → Since x s (p.mutation.apply g' i) := by
      intro g' h'
      have promoted : ∀ y, Since x s (g'.see y i) := by
        intro y
        refine ⟨(see_here g' y x i).mpr (.inr h'.1), ?_⟩
        by_cases hxy : x = y
        · subst hxy; exact Nat.le_trans le (Nat.le_of_eq (upd_same _ _ _).symm)
        · exact Nat.le_trans h'.2 (Nat.le_of_eq (upd_other _ _ hxy).symm)
      cases p.mutation with
      | grant y => exact promoted y
      | elect y => exact promoted y
      | remove y => exact h'
      | revoke y => exact h'
      | configure c => exact h'
      | move a k => exact h'
      | accept k => exact h'
    have h' := applied { g with proposals := g.proposals.filter (·.id != p.id) } h
    have silence : S ≤ (p.mutation.apply
        { g with proposals := g.proposals.filter (·.id != p.id) } i).config.silence := by
      cases hm : p.mutation with
      | configure c => exact low.2 p hp c hm
      | move a k => exact low.1
      | accept k => exact low.1
      | remove y => exact low.1
      | grant y => exact low.1
      | revoke y => exact low.1
      | elect y => exact low.1
    unfold lapse
    refine hush_since (g := cleanup _) h' fun c => ?_
    have := (List.mem_filter.mp c).2
    simp only [decide_eq_true_eq, cleanup] at this
    have := h'.2
    omega
  · exact h

theorem enactFull_since {x : Ident} {s S t i : Nat} (recent : t ≤ s + S)
    (le : s ≤ i) (due : i ≤ t) :
    ∀ (n : Nat) (acc : Group × List Happening), Since x s acc.1 →
      AtLeastSilence S acc.1 → Since x s (enactFull i n acc).1 := by
  intro n
  induction n with
  | zero => intro _ h _; exact h
  | succ n ih =>
    intro acc h low
    unfold enactFull
    split
    · exact h
    · rename_i p hp
      have mem := List.mem_of_find?_eq_some hp
      exact ih ((enact acc.1 i p).1, acc.2 ++ (enact acc.1 i p).2)
        (enact_since h low mem recent le due) (low.later (later_enact mem))

theorem enactFull_seen_le {t H : Nat} (ht : t ≤ H) (x : Ident) :
    ∀ (n : Nat) (acc : Group × List Happening), acc.1.seen x ≤ H →
      (enactFull t n acc).1.seen x ≤ H := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ n ih =>
    intro acc h
    unfold enactFull
    split
    · exact h
    · rename_i p _
      refine ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2) ?_
      show (enact acc.1 t p).1.seen x ≤ H
      rcases enact_seen acc.1 t p x with e | e
      · rw [e]; exact h
      · rw [e]; exact ht

theorem advance_seen_le {g : Group} {t : Nat} {x : Ident} (h : g.seen x ≤ t) :
    (advance g t).1.seen x ≤ t := by
  suffices ∀ (n now : Nat) (g' : Group), g'.seen x ≤ t →
      (advanceFrom t n now g').1.seen x ≤ t from this _ _ g h
  intro n
  induction n with
  | zero => intro _ _ h; exact h
  | succ n ih =>
    intro now g' h
    unfold advanceFrom
    split
    · exact h
    · rename_i i k hk
      refine ih i _ ?_
      rcases nextTick_some hk with ⟨who, rfl, _⟩ | ⟨p, rfl, hp⟩
      · show (hush g' i who).1.seen x ≤ t
        rw [(hush_keeps _ _ _).2.2.2.1]; exact h
      · obtain ⟨_, _, _, _, due⟩ := mem_deadlines.mp hp
        refine enactFull_seen_le due x _ _ ?_
        show (enact g' i p).1.seen x ≤ t
        rcases enact_seen g' i p x with e | e
        · rw [e]; exact h
        · rw [e]; exact due

/-- In a history whose times never go back, nobody was last seen after the
    group's last recorded time. -/
theorem seen_le_last (skew : Nat) (chain : List Action)
    (times : chain.Pairwise fun a b => a.time ≤ b.time) (x : Ident) :
    (group C skew chain).seen x ≤ (group C skew chain).last ∧
      ∀ t, (∀ a ∈ chain, a.time ≤ t) → (group C skew chain).last ≤ t := by
  suffices ∀ rev : List Action,
      (rev.reverse.Pairwise fun a b => a.time ≤ b.time) →
      (group C skew rev.reverse).seen x ≤ (group C skew rev.reverse).last ∧
        ∀ t, (∀ a ∈ rev.reverse, a.time ≤ t) →
          (group C skew rev.reverse).last ≤ t by
    have := this chain.reverse (by rwa [List.reverse_reverse])
    rwa [List.reverse_reverse] at this
  intro rev
  induction rev with
  | nil =>
    intro _
    exact ⟨Nat.le_refl _, fun _ _ => Nat.zero_le _⟩
  | cons a rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = c at ih ⊢
    intro sorted
    rw [List.pairwise_append] at sorted
    obtain ⟨old, _, before⟩ := sorted
    obtain ⟨seen, bound⟩ := ih old
    have le : (group C skew c).last ≤ a.time :=
      bound _ fun b hb => before b hb a (.head _)
    by_cases come : a.payload.isCome = true
    · obtain ⟨to, key, hp⟩ := is_come come
      rw [group_append, step_come _ _ _ _ hp]
      refine ⟨?_, fun t h => by
        rw [arrive_last]; exact h a (List.mem_append_right _ (.head _))⟩
      rw [arrive_last]
      rcases arrive_cases skew (group C skew c) a.time a.signer ⟨some to, key⟩
        with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
      · exact Nat.le_trans seen le
      refine enactFull_seen_le (Nat.le_refl _) x _ (cleanup _, []) ?_
      show (if (group C skew c).members.contains x then a.time
        else (group C skew c).seen x) ≤ a.time
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans seen le
    have other : a.payload.isCome = false := by simpa using come
    rw [group_append, step_group _ _ _ _ other]
    refine ⟨?_, fun t h => h a (List.mem_append_right _ (.head _))⟩
    have ran : (advance (group C skew c) a.time).1.seen x ≤ a.time :=
      advance_seen_le (Nat.le_trans seen le)
    have ready : ((group C skew c).ready a).seen x ≤ a.time := by
      show upd (advance (group C skew c) a.time).1.seen a.signer a.time x ≤ _
      by_cases hx : x = a.signer
      · subst hx; exact Nat.le_of_eq (upd_same _ _ _)
      · rw [upd_other _ _ hx]; exact ran
    have acted : (direct (idOf C a) ((group C skew c).ready a) a).seen x ≤
        a.time := by
      unfold direct
      cases a.payload with
      | add y =>
        show upd ((group C skew c).ready a).seen y a.time x ≤ _
        by_cases hx : x = y
        · subst hx; exact Nat.le_of_eq (upd_same _ _ _)
        · rw [upd_other _ _ hx]; exact ready
      | _ => exact ready
    exact enactFull_seen_le (Nat.le_refl _) x _ (cleanup _, []) acted

/-- Nobody is treated as silent before a silence period has passed since they
    were last seen: with every period in force or proposed at least `S`, a
    present signer is still present `S` later. -/
theorem no_early_lapse {g : Group} {x : Ident} {S t : Nat}
    (low : AtLeastSilence S g) (here : g.here x = true)
    (seen : g.seen x ≤ g.last) (recent : t ≤ g.seen x + S) :
    (advance g t).1.here x = true := by
  suffices ∀ (n now : Nat) (g' : Group), g.seen x ≤ now →
      AtLeastSilence S g' → Since x (g.seen x) g' →
      (advanceFrom t n now g').1.here x = true from
    this _ _ g seen low ⟨here, Nat.le_refl _⟩
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact h.1
  | succ n ih =>
    intro now g' le low h
    unfold advanceFrom
    split
    · exact h.1
    · rename_i i k hk
      have next : g.seen x ≤ i ∧ Since x (g.seen x) (tick g' i k).1 := by
        rcases nextTick_some hk with ⟨who, rfl, _, quiet, _⟩ | ⟨p, rfl, hp⟩
        · have at_ : ∀ y ∈ who, now ≤ i ∧ i ≤ t ∧ g'.seen y + g'.config.silence < i := by
            intro y hy
            have := quiet y hy
            simp only [silences, List.mem_filterMap] at this
            obtain ⟨z, _, hz⟩ := this
            split at hz
            · simp at hz
              obtain ⟨rfl, rfl⟩ := hz
              exact ⟨Nat.le_max_left _ _, by assumption,
                Nat.lt_of_succ_le (Nat.le_max_right _ _)⟩
            · cases hz
          have out : x ∉ who := by
            intro hx
            obtain ⟨_, hit, lt⟩ := at_ x hx
            have := h.2
            have := low.1
            omega
          have leI : g.seen x ≤ i := by
            cases who with
            | nil => contradiction
            | cons y ys => exact Nat.le_trans le (at_ y (.head _)).1
          exact ⟨leI, hush_since h out⟩
        · obtain ⟨mem, d, hd, hi, due⟩ := mem_deadlines.mp hp
          have leI : g.seen x ≤ i := Nat.le_trans le (hi ▸ Nat.le_max_left _ _)
          have after := enact_since h low mem recent leI due
          exact ⟨leI, enactFull_since recent leI due _ _ after
            (low.later (later_enact mem))⟩
      exact ih i _ next.1 (low.later (later_tick hk)) next.2

/-- The same for any group the server holds. -/
theorem no_early_lapse_reachable {s : State} (h : Reachable C skew judge s)
    (g : GroupId) {x : Ident} {S t : Nat}
    (low : AtLeastSilence S (group C skew (s.chain g)))
    (here : (group C skew (s.chain g)).here x = true)
    (recent : t ≤ (group C skew (s.chain g)).seen x + S) :
    (advance (group C skew (s.chain g)) t).1.here x = true :=
  no_early_lapse low here
    (seen_le_last C skew _ ((inv_reachable C h).times g) x).1 recent

/-! ## Leaving, the application, and time -/

/-- Leaving is refused only by the last-admin guard: a fresh, signed, linked
    leave of a member that keeps the guard is admitted. -/
theorem leave_admitted (s : State) (a : Action) (hl : a.payload = .leave)
    (sig : C.sigOk a = true) (tipped : tip C (s.kel a.signer) = some a.p)
    (headed : head C (s.chain a.gid) = a.prev)
    (timely : fresh skew now (group C skew (s.chain a.gid)).last a.time = true)
    (member : a.signer ∈ (advance (group C skew (s.chain a.gid)) a.time).1.members)
    (guard : guardOk (direct 0
      ((advance (group C skew (s.chain a.gid)) a.time).1.see a.signer a.time)
      a).roster = true) :
    admit C skew judge now s a = some (s.append a) := by
  refine (admit_some C).mpr ⟨⟨sig, tipped, headed, ?_, ?_⟩, rfl⟩
  · simp [hl, Payload.isGenesis]
  · have on : (group C skew (s.chain a.gid)).judgedOn a =
        (advance (group C skew (s.chain a.gid)) a.time).1 := by
      simp [Group.judgedOn, hl, Payload.isCome]
    simp only [groupOk, Bool.and_eq_true, on]
    refine ⟨⟨⟨timely, ?_⟩, ?_⟩, by simp [appOk, hl]⟩
    · rw [hl]; simpa [Payload.isGenesis] using member
    · simpa [membershipOk, hl] using guard

/-- The application has no say over anything but its own data: admission of
    any other action is the same whatever the application's judge. -/
theorem judge_irrelevant (judge' : Judge) (s : State) (a : Action)
    (h : ∀ d, a.payload ≠ .app d) :
    admit C skew judge now s a = admit C skew judge' now s a := by
  have same : ∀ j : Judge, appOk j (s.chain a.gid) a = true := by
    intro j
    unfold appOk
    split
    · exact absurd ‹_› (h _)
    · rfl
  unfold admit
  have : Admissible C skew judge now s a = Admissible C skew judge' now s a := by
    unfold Admissible groupOk
    rw [same judge, same judge']
  simp only [this]

/-- An application action is in a chain only if the judge accepted it: a
    refused one is never stored. -/
theorem app_was_accepted (s s' : State) (a : Action) (d : Nat)
    (hd : a.payload = .app d)
    (h : admit C skew judge now s a = some s') :
    judge (s.chain a.gid) a = true := by
  have rules := (admissible_rules C ((admit_some C).mp h).1).2.2.2.2.2
  simpa [appOk, hd] using rules

/-- Recorded time never goes back. -/
theorem time_never_goes_back (s : State) (h : Reachable C skew judge s)
    (g : GroupId) : (s.chain g).Pairwise fun a b => a.time ≤ b.time :=
  (inv_reachable C h).times g

end KelGroups.Sovereign
