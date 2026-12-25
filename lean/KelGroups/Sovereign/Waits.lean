/-
  KelGroups.Sovereign.Waits — a wait starts when the group first lets the
  proposal pass, whether or not somebody signs then.

  Time passing is a walk through instants: members going silent and deadlines.
  Each instant starts the waits it makes possible (`tick`, `start`), with the
  same `mark` an action uses. So a proposal that passes among those present has
  a deadline at every instant, and everybody who runs the same history to the
  same time reads the same deadlines, in one step or in several.
-/
import KelGroups.Sovereign.Majority
import KelGroups.Sovereign.NeverStalls
import KelGroups.Sovereign.Promises

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

/-! ## A passing proposal has a deadline -/

/-- After an instant, every proposal that passes among those present has a
    deadline. -/
theorem marked_after_tick (skew : Nat) (g : Group) (i : Nat) (k : Tick) :
    ∀ q ∈ (tick skew g i k).1.proposals,
      passesPresent (tick skew g i k).1 q = true → q.due.isSome = true := by
  intro q hq pass
  obtain ⟨p, _, e⟩ := mem_start hq
  cases hd : p.due with
  | some d =>
    rw [hd] at e
    simp only [Option.isSome_some, if_true] at e
    rw [e, hd]; rfl
  | none =>
    rw [hd] at e
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at e
    have same : passesPresent (tick skew g i k).1 q =
        passesPresent (settle g i k).1 p := by rw [e]; rfl
    rw [same] at pass
    rw [e]
    show (if _ then some _ else Option.none).isSome = true
    rw [if_pos pass]; rfl

/-- At every instant of the time that passes after a recorded history, a
    proposal that passes among those present has a deadline. -/
theorem passing_has_deadline (skew : Nat) (chain : List Action) (t : Nat) :
    ∀ s h, Instant skew t (group C skew chain) s h →
      ∀ p ∈ h.proposals, passesPresent h p = true → p.due.isSome = true := by
  intro s h at_
  cases at_ with
  | first =>
    intro p hp pass
    rw [judged C skew chain p hp]; exact pass
  | next _ _ => exact marked_after_tick skew _ _ _

/-- So has the group run forward to any time. -/
theorem passing_has_deadline_at (skew : Nat) (chain : List Action) (t : Nat) :
    ∀ p ∈ (advance skew (group C skew chain) t).1.proposals,
      passesPresent (advance skew (group C skew chain) t).1 p = true →
        p.due.isSome = true := by
  have walk : ∀ (n now : Nat) (h : Group),
      (∀ p ∈ h.proposals, passesPresent h p = true → p.due.isSome = true) →
      ∀ p ∈ (advanceFrom skew t n now h).1.proposals,
        passesPresent (advanceFrom skew t n now h).1 p = true →
          p.due.isSome = true := by
    intro n
    induction n with
    | zero => intro _ _ all; exact all
    | succ n ih =>
      intro now h all
      unfold advanceFrom
      split
      · exact all
      · rename_i i k _
        exact ih i _ (marked_after_tick skew h i k)
  refine walk _ _ _ fun p hp pass => ?_
  rw [judged C skew chain p hp]; exact pass

/-- The deadline an instant starts is the one an action of that time would give:
    the instant, the skew and the wait then in force. -/
theorem wait_starts_at_the_instant (skew : Nat) (g : Group) (i : Nat) (k : Tick) :
    ∀ p ∈ (settle g i k).1.proposals, p.due = Option.none →
      passesPresent (settle g i k).1 p = true →
      { p with due := some (i + skew + (settle g i k).1.config.wait) } ∈
        (tick skew g i k).1.proposals := by
  intro p hp none pass
  refine List.mem_map.mpr ⟨p, hp, ?_⟩
  simp only [none, Option.isSome_none, Bool.false_eq_true, if_false]
  unfold mark
  rw [if_pos pass, none]; rfl

/-! ## Signing still stops it

After a recorded action a deadline stands exactly on the proposals that pass
among those present (`judged`), however the wait started. So an admin who signs
in time and takes the majority away stops it, and no election survives an
admin's signature. -/

theorem admin_stops_election (skew : Nat) (chain : List Action) (a : Action)
    (admin : a.signer ∈ (group C skew (chain ++ [a])).admins) :
    ∀ p ∈ (group C skew (chain ++ [a])).proposals, p.mutation.isElect = true →
      p.due = Option.none := by
  intro p hp elect
  have present : a.signer ∈ (group C skew (chain ++ [a])).presentAdmins := by
    rw [group_append] at admin ⊢
    exact return_restores (idOf C) skew _ a admin
  have no : passesPresent (group C skew (chain ++ [a])) p = false := by
    unfold passesPresent
    rw [if_pos elect]
    have : (group C skew (chain ++ [a])).presentAdmins.isEmpty = false := by
      cases h : (group C skew (chain ++ [a])).presentAdmins with
      | nil => rw [h] at present; cases present
      | cons _ _ => rfl
    rw [this, Bool.false_and]
  have same := judged C skew (chain ++ [a]) p hp
  cases hd : p.due with
  | none => rfl
  | some d => rw [hd, no] at same; cases same

/-! ## In one step or in several -/

theorem filterMap_same {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x (.head _),
      ih fun y hy => h y (.tail _ hy)]

/-- An earliest entry among those up to a time is the earliest of all. -/
theorem earliest_filter {α : Type} (s : Nat) :
    ∀ (l : List (Nat × α)) (y : Nat × α),
      earliest (l.filter fun e => decide (e.1 ≤ s)) = some y →
        earliest l = some y := by
  intro l
  induction l with
  | nil => intro y h; cases h
  | cons x xs ih =>
    intro y h
    have low : y.1 ≤ s := by
      have := (List.mem_filter.mp (earliest_mem h)).2
      simpa using this
    by_cases hx : x.1 ≤ s
    · rw [List.filter_cons_of_pos (by simpa using hx)] at h
      simp only [earliest] at h ⊢
      cases hf : earliest (xs.filter fun e => decide (e.1 ≤ s)) with
      | some z =>
        rw [hf] at h
        rw [ih z hf]
        exact h
      | none =>
        rw [hf] at h
        cases h
        cases hxs : earliest xs with
        | none => rfl
        | some z =>
          have out : ¬ z.1 ≤ s := fun le => by
            have : z ∈ xs.filter fun e => decide (e.1 ≤ s) :=
              List.mem_filter.mpr ⟨earliest_mem hxs, by simpa using le⟩
            rw [earliest_eq_none hf] at this; cases this
          show (if z.1 < x.1 then some z else some x) = some x
          rw [if_neg (by omega)]
    · rw [List.filter_cons_of_neg (by simpa using hx)] at h
      simp only [earliest, ih y h]
      rw [if_pos (by omega)]

theorem silences_filter (g : Group) (now : Nat) {s t : Nat} (st : s ≤ t) :
    silences g now s = (silences g now t).filter fun e => decide (e.1 ≤ s) := by
  unfold silences
  rw [List.filter_filterMap]
  refine filterMap_same fun x _ => ?_
  by_cases h : max now (g.seen x + g.config.silence + 1) ≤ s
  · have h' : max now (g.seen x + g.config.silence + 1) ≤ t := by omega
    simp only [if_pos h, if_pos h', Option.filter_some, decide_eq_true h, if_true]
  · by_cases h' : max now (g.seen x + g.config.silence + 1) ≤ t
    · simp only [if_neg h, if_pos h', Option.filter_some, decide_eq_false h,
        Bool.false_eq_true, if_false]
    · simp only [if_neg h, if_neg h', Option.filter_none]

theorem deadlines_filter (g : Group) (now : Nat) {s t : Nat} (st : s ≤ t) :
    deadlines g now s = (deadlines g now t).filter fun e => decide (e.1 ≤ s) := by
  unfold deadlines
  rw [List.filter_filterMap]
  refine filterMap_same fun p _ => ?_
  cases hd : p.due with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    by_cases h : max now d ≤ s
    · have h' : max now d ≤ t := by omega
      simp only [if_pos h, if_pos h', Option.filter_some, decide_eq_true h, if_true]
    · by_cases h' : max now d ≤ t
      · simp only [if_neg h, if_pos h', Option.filter_some, decide_eq_false h,
          Bool.false_eq_true, if_false]
      · simp only [if_neg h, if_neg h', Option.filter_none]

/-- The next thing to happen up to a time is the next thing to happen up to any
    later one. -/
theorem nextTick_further {g : Group} {now s t i : Nat} {k : Tick} (st : s ≤ t)
    (h : nextTick g now s = some (i, k)) : nextTick g now t = some (i, k) := by
  have hit : i ≤ s := nextTick_le h
  have quiet : ∀ y, earliest (silences g now s) = some y →
      earliest (silences g now t) = some y := fun y e =>
    earliest_filter s _ y (silences_filter g now st ▸ e)
  have dead : ∀ y, earliest (deadlines g now s) = some y →
      earliest (deadlines g now t) = some y := fun y e =>
    earliest_filter s _ y (deadlines_filter g now st ▸ e)
  have batch : ∀ j, j ≤ s → (silences g now t).filter (·.1 == j) =
      (silences g now s).filter (·.1 == j) := fun j hj => by
    rw [silences_filter g now st, List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    by_cases he : e.1 = j
    · subst he; simp [hj]
    · simp [he]
  have far_s : ∀ e ∈ deadlines g now t, earliest (deadlines g now s) = Option.none →
      s < e.1 := fun e he none => by
    refine Nat.lt_of_not_le fun le => ?_
    have : e ∈ deadlines g now s := by
      rw [deadlines_filter g now st]
      exact List.mem_filter.mpr ⟨he, by simpa using le⟩
    rw [earliest_eq_none none] at this; cases this
  have far_q : ∀ e ∈ silences g now t, earliest (silences g now s) = Option.none →
      s < e.1 := fun e he none => by
    refine Nat.lt_of_not_le fun le => ?_
    have : e ∈ silences g now s := by
      rw [silences_filter g now st]
      exact List.mem_filter.mpr ⟨he, by simpa using le⟩
    rw [earliest_eq_none none] at this; cases this
  unfold nextTick at h ⊢
  simp only at h ⊢
  cases hq : earliest (silences g now s) with
  | some q =>
    have qlow : q.1 ≤ s := by
      have := (mem_silences.mp (earliest_mem (l := silences g now s) hq)).2.2
      exact this
    rw [quiet q hq]
    rw [hq] at h
    simp only [Option.map_some] at h ⊢
    rw [batch q.1 qlow]
    cases hd : earliest (deadlines g now s) with
    | some d =>
      rw [dead d hd]
      rw [hd] at h
      exact h
    | none =>
      rw [hd] at h
      cases ht : earliest (deadlines g now t) with
      | none => exact h
      | some d =>
        have := far_s d (earliest_mem ht) hd
        simp only
        rw [if_neg (by omega)]
        exact h
  | none =>
    rw [hq] at h
    simp only [Option.map_none] at h
    cases hd : earliest (deadlines g now s) with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      rw [dead d hd]
      simp only at h
      cases h
      cases ht : earliest (silences g now t) with
      | none => rfl
      | some q =>
        have := far_q q (earliest_mem ht) hq
        simp only [Option.map_some]
        rw [if_pos (by omega)]

/-- When nothing more happens up to \`s\` from the instant \`now\`, what happens
    next is the same seen from any earlier instant. -/
theorem nextTick_since {g : Group} {before now s t : Nat} (le : before ≤ now)
    (low : now ≤ s) (quiet : nextTick g now s = Option.none) :
    nextTick g before t = nextTick g now t := by
  obtain ⟨hs, hd⟩ := nextTick_none quiet
  have silent : silences g before t = silences g now t := by
    refine filterMap_same fun x hx => ?_
    have far : s < max now (g.seen x + g.config.silence + 1) := by
      refine Nat.lt_of_not_le fun h => ?_
      have : (max now (g.seen x + g.config.silence + 1), x) ∈ silences g now s :=
        mem_silences.mpr ⟨hx, rfl, h⟩
      rw [hs] at this; cases this
    have e : max before (g.seen x + g.config.silence + 1) =
        max now (g.seen x + g.config.silence + 1) := by omega
    simp only [e]
  have dead : deadlines g before t = deadlines g now t := by
    refine filterMap_same fun p hp => ?_
    cases h : p.due with
    | none => rfl
    | some d =>
      have far : s < max now d := by
        refine Nat.lt_of_not_le fun le' => ?_
        have : (max now d, p) ∈ deadlines g now s :=
          mem_deadlines.mpr ⟨hp, d, h, rfl, le'⟩
        rw [hd] at this; cases this
      have e : max before d = max now d := by omega
      simp only [Option.bind_some, e]
  unfold nextTick
  rw [silent, dead]

/-- How much can still happen: without members, nothing but waits ending. -/
def left (g : Group) : Nat :=
  if g.members = [] then g.proposals.length else pending g

theorem tick_left {skew : Nat} {g : Group} {now t i : Nat} {k : Tick} (s : Sound g)
    (h : nextTick g now t = some (i, k)) : left (tick skew g i k).1 < left g := by
  have less := tick_pending (skew := skew) s h
  have sub := (aged_tick (skew := skew) h).members
  have none : ∀ g' : Group, g'.members = [] → pending g' = 2 * g'.proposals.length :=
    fun g' e => by simp [pending, Group.presentMembers, e]
  unfold left
  by_cases hg : g.members = []
  · have ht : (tick skew g i k).1.members = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        have := sub x hx
        rw [hg] at this; cases this
    rw [none g hg, none _ ht] at less
    rw [if_pos ht, if_pos hg]; omega
  · rw [if_neg hg]
    split
    · unfold pending at less ⊢; omega
    · exact less

theorem left_fuel (g : Group) :
    left g ≤ (g.proposals.length + 1) * (g.members.length + 1) := by
  unfold left
  split
  · rename_i e; simp [e]
  · rename_i ne
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ ne
    exact fuel_enough hm

/-- Fuel that covers what can still happen is as good as any other. -/
theorem advanceFrom_fuel (skew t : Nat) :
    ∀ (n m now : Nat) (g : Group), Sound g → left g ≤ n → left g ≤ m →
      advanceFrom skew t n now g = advanceFrom skew t m now g := by
  have still : ∀ (now : Nat) (g : Group), Sound g → left g = 0 →
      nextTick g now t = Option.none := by
    intro now g s z
    cases h : nextTick g now t with
    | none => rfl
    | some e =>
      have := tick_left (skew := skew) s (i := e.1) (k := e.2) h
      omega
  intro n
  induction n with
  | zero =>
    intro m now g s hn _
    rw [advanceFrom_none (still now g s (by omega)),
      advanceFrom_none (still now g s (by omega))]
  | succ n ih =>
    intro m now g s hn hm
    cases h : nextTick g now t with
    | none => rw [advanceFrom_none h, advanceFrom_none h]
    | some e =>
      obtain ⟨i, k⟩ := e
      have less := tick_left (skew := skew) s h
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have next := ih m' i (tick skew g i k).1 ((aged_tick h).sound s)
        (by omega) (by omega)
      simp only [advanceFrom, h, next]

/-- The walk towards \`t\` goes first through the walk to any earlier \`s\`. -/
theorem advanceFrom_split (skew : Nat) {s t : Nat} (st : s ≤ t) :
    ∀ (n now : Nat) (g : Group), Sound g → left g ≤ n →
      ∃ now' g' hs, advanceFrom skew s n now g = (g', hs) ∧ Sound g' ∧
        left g' ≤ n ∧ g'.last = g.last ∧ nextTick g' now' s = Option.none ∧
        (now' = now ∨ now ≤ now' ∧ now' ≤ s) ∧
        advanceFrom skew t n now g =
          ((advanceFrom skew t n now' g').1,
            hs ++ (advanceFrom skew t n now' g').2) := by
  intro n
  induction n with
  | zero =>
    intro now g sound hn
    refine ⟨now, g, [], rfl, sound, hn, rfl, ?_, .inl rfl, rfl⟩
    cases h : nextTick g now s with
    | none => rfl
    | some e =>
      have := tick_left (skew := skew) sound (i := e.1) (k := e.2) h
      omega
  | succ n ih =>
    intro now g sound hn
    cases h : nextTick g now s with
    | none =>
      exact ⟨now, g, [], advanceFrom_none h _, sound, hn, rfl, h, .inl rfl, rfl⟩
    | some e =>
      obtain ⟨i, k⟩ := e
      have further := nextTick_further st h
      have less := tick_left (skew := skew) sound h
      have aged := aged_tick (skew := skew) h
      have low : now ≤ i := by
        rcases nextTick_some h with ⟨who, rfl, hne, hin, _⟩ | ⟨p, rfl, hp⟩
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
          have := (mem_silences.mp (hin y hy)).2.1
          omega
        · obtain ⟨_, _, _, e, _⟩ := mem_deadlines.mp hp
          omega
      have hit := nextTick_le h
      obtain ⟨now', g', hs, a, sound', hl, last, quiet, at_, b⟩ :=
        ih i (tick skew g i k).1 (aged.sound sound) (by omega)
      refine ⟨now', g', (tick skew g i k).2 ++ hs, ?_, sound', by omega,
        last.trans aged.last, quiet, .inr ?_, ?_⟩
      · simp only [advanceFrom, h, a]
      · rcases at_ with rfl | ⟨le, up⟩
        · exact ⟨low, hit⟩
        · exact ⟨by omega, up⟩
      · have same : advanceFrom skew t n now' g' =
            advanceFrom skew t (n + 1) now' g' :=
          advanceFrom_fuel skew t _ _ _ _ sound' hl (by omega)
        have step : advanceFrom skew t (n + 1) now g =
            ((advanceFrom skew t n i (tick skew g i k).1).1,
              (tick skew g i k).2 ++
                (advanceFrom skew t n i (tick skew g i k).1).2) := by
          simp only [advanceFrom, further]
        rw [step, b, ← same, List.append_assoc]

/-- Running a group forward to \`s\` and then to \`t\` gives the group, and what
    happened, of running it to \`t\` at once. -/
theorem in_one_step_or_two {skew : Nat} {g : Group} (sound : Sound g) {s t : Nat}
    (st : s ≤ t) :
    advance skew g t =
      ((advance skew (advance skew g s).1 t).1,
        (advance skew g s).2 ++ (advance skew (advance skew g s).1 t).2) := by
  have fuel := left_fuel g
  obtain ⟨now', g', hs, a, sound', hl, last, quiet, at_, b⟩ :=
    advanceFrom_split skew st _ g.last g sound fuel
  have first : advance skew g s = (g', hs) := a
  rw [first]
  have again : advance skew g' t =
      advanceFrom skew t ((g.proposals.length + 1) * (g.members.length + 1))
        now' g' := by
    unfold advance
    rw [advanceFrom_fuel skew t _ _ _ _ sound' (left_fuel g') hl,
      last]
    rcases at_ with rfl | ⟨le, up⟩
    · rfl
    · have same : nextTick g' g.last t = nextTick g' now' t :=
        nextTick_since le up quiet
      generalize (g.proposals.length + 1) * (g.members.length + 1) = n
      cases n with
      | zero => rfl
      | succ n => simp only [advanceFrom, same]
  rw [again]
  exact b

/-- So for every group a server holds. -/
theorem in_one_step_or_two_reachable {skew : Nat} {judge : Judge} {st : State}
    (reach : Reachable C skew judge st) (gid : GroupId) {s t : Nat} (le : s ≤ t) :
    advance skew (group C skew (st.chain gid)) t =
      ((advance skew (advance skew (group C skew (st.chain gid)) s).1 t).1,
        (advance skew (group C skew (st.chain gid)) s).2 ++
          (advance skew (advance skew (group C skew (st.chain gid)) s).1 t).2) :=
  in_one_step_or_two ((inv_reachable C reach).sound gid) le

end KelGroups.Sovereign
