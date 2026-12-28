/-
  KelGroups.Sovereign.TakeBack — whoever made a proposal can take it back,
  until it takes effect.

  Only its proposer can. Taking it back is a sign of presence and that one
  proposal less. It is gone for good: no approval of it is admitted again. And
  no open proposal is without an end, because its proposer keeps the standing
  to take it back.
-/
import KelGroups.Sovereign.Fly
import KelGroups.Sovereign.NeverStalls
import KelGroups.Sovereign.Theorems

namespace KelGroups.Sovereign

open KERI.Crypto

/-! ## What time leaves undone: nothing -/

/-- No open proposal is approved by a majority of all the admins. -/
def Settled (g : Group) : Prop := ∀ p ∈ g.proposals, passesFull g p = false

/-- Fewer approvals and fewer admins present pass nothing more. -/
theorem passesFull_mono {g g' : Group} {p p' : Proposal} (pass : passesFull g' p' = true)
    (admins : g'.admins = g.admins) (mutation : p'.mutation = p.mutation) (proposer : p'.proposer = p.proposer)
    (less : ∀ x ∈ p'.approvals, g'.here x = true → x ∈ p.approvals ∧ g.here x = true) :
    passesFull g p = true := by
  have say : ∃ f : Ident → Bool, ∀ (h : Group), h.admins = g.admins →
      ∀ B, h.withSay p.mutation B = B.filter f := by
    have all : ∀ B : List Ident, B = B.filter fun _ => true := fun B =>
      (List.filter_eq_self.mpr fun _ _ => rfl).symm
    unfold Group.withSay
    by_cases three : 3 ≤ g.admins.length
    · cases p.mutation <;> first
        | exact ⟨fun _ => true, fun _ _ => all⟩
        | exact ⟨_, fun h e _ => if_pos (e ▸ three)⟩
    · cases p.mutation <;> first
        | exact ⟨fun _ => true, fun _ _ => all⟩
        | exact ⟨fun _ => true, fun h e B => (if_neg (e ▸ three)).trans (all B)⟩
  obtain ⟨f, hf⟩ := say
  simp only [passesFull, Bool.and_eq_true, decide_eq_true_eq, mutation, proposer] at pass ⊢
  obtain ⟨⟨elect, voters⟩, enough⟩ := pass
  rw [hf g' admins, admins] at voters enough
  rw [hf g' admins] at enough
  refine ⟨⟨elect, by rw [hf g rfl]; exact voters⟩, ?_⟩
  rw [hf g rfl, hf g rfl]
  refine Nat.le_trans enough ?_
  unfold counted Group.presentAdmins
  refine List.Sublist.length_le ?_
  rw [admins, List.filter_filter, List.filter_filter, List.filter_filter,
    List.filter_filter]
  refine filter_sublist_filter _ fun x hx => ?_
  simp only [Bool.and_eq_true, proposer] at hx ⊢
  obtain ⟨⟨⟨approved, own⟩, say_⟩, here⟩ := hx
  obtain ⟨was, present⟩ := less x (List.contains_iff_mem.mp approved) here
  exact ⟨⟨⟨List.contains_iff_mem.mpr was, own⟩, say_⟩, present⟩

theorem hush_settled {g : Group} (h : Settled g) (t : Nat) (who : List Ident) :
    Settled (hush g t who).1 := by
  intro q hq
  cases e : who.isEmpty with
  | true =>
    have same : hush g t who = (g, []) := by simp [hush, e]
    rw [same] at hq ⊢; exact h q hq
  | false =>
    have keep := hush_keeps g t who
    unfold hush at hq
    simp only [e, Bool.false_eq_true, if_false] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    refine Bool.eq_false_iff.mpr fun pass => Bool.eq_false_iff.mp (h p hp) ?_
    refine passesFull_mono pass keep.2.1 rfl rfl (fun x hx here => ?_)
    rw [hush_here] at here
    simp only [Bool.and_eq_true] at here
    exact ⟨(List.mem_filter.mp hx).1, here.1⟩

theorem tick_settled {g : Group} {now t i : Nat} {k : Tick} (h : Settled g)
    (next : nextTick g now t = some (i, k)) : Settled (tick g i k).1 := by
  rcases nextTick_some next with ⟨who, rfl, _⟩ | ⟨p, rfl, _⟩
  · exact hush_settled h i who
  · exact enactFull_settles i _ _ (Nat.le_refl _)

theorem advanceFrom_settled (t : Nat) :
    ∀ (n now : Nat) (g : Group), Settled g → Settled (advanceFrom t n now g).1 := by
  intro n
  induction n with
  | zero => intro _ _ h; exact h
  | succ n ih =>
    intro now g h
    unfold advanceFrom
    split
    · exact h
    · rename_i i k next
      exact ih i _ (tick_settled h next)

theorem advance_settled {g : Group} (h : Settled g) (t : Nat) :
    Settled (advance g t).1 :=
  advanceFrom_settled t _ _ g h

/-- A signer who comes back brings no approval with them. -/
theorem see_settled {g : Group} (h : Settled g) (s : Sound g) (x : Ident) (t : Nat) :
    Settled (g.see x t) := by
  intro p hp
  change p ∈ g.proposals at hp
  refine Bool.eq_false_iff.mpr fun pass => Bool.eq_false_iff.mp (h p hp) ?_
  refine passesFull_mono pass rfl rfl rfl (fun y hy _ => ?_)
  exact ⟨hy, s.approvals_here p hp y hy⟩

theorem cleanup_settled {g : Group} (h : Settled g) : Settled (cleanup g) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have mem := (List.mem_filter.mp hp).1
  refine Bool.eq_false_iff.mpr fun pass => Bool.eq_false_iff.mp (h p mem) ?_
  refine passesFull_mono pass rfl rfl rfl (fun y hy here => ?_)
  exact ⟨(List.mem_filter.mp hy).1, here⟩

theorem advanceFrom_quiet (t : Nat) :
    ∀ (n now : Nat) (g : Group), now ≤ t → Sound g → pending g ≤ n →
      ∃ now' ≤ t, nextTick (advanceFrom t n now g).1 now' t = none := by
  intro n
  induction n with
  | zero =>
    intro now g le _ hn
    refine ⟨now, le, ?_⟩
    have hp : g.proposals = [] := List.length_eq_zero_iff.mp (by unfold pending at hn; omega)
    have hm : g.presentMembers = [] :=
      List.length_eq_zero_iff.mp (by unfold pending at hn; omega)
    show nextTick g now t = none
    simp [nextTick, silences, deadlines, hp, hm, earliest]
  | succ n ih =>
    intro now g le s hn
    unfold advanceFrom
    split
    · rename_i h
      exact ⟨now, le, h⟩
    · rename_i i k next
      have less := tick_pending s next
      have by_t : i ≤ t := by
        rcases nextTick_some next with ⟨who, rfl, ne, hin, _⟩ | ⟨p, rfl, hp⟩
        · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ ne
          exact (mem_silences.mp (hin y hy)).2.2
        · obtain ⟨_, _, _, _, hle⟩ := mem_deadlines.mp hp
          exact hle
      exact ih i _ by_t ((later_tick next).sound s) (by omega)

/-- Run forward to a time, a group has no wait left that ends by it. -/
theorem advance_leaves_nothing_due {g : Group} {t : Nat} (s : Sound g)
    (somebody : 0 < g.members.length) (h : g.last ≤ t) :
    ∀ p ∈ (advance g t).1.proposals, ∀ d, p.due = some d → t < d := by
  have fuel : pending g ≤ (g.proposals.length + 1) * (g.members.length + 1) := by
    have present : g.presentMembers.length ≤ g.members.length := List.length_filter_le _ _
    have := Nat.le_mul_of_pos_right g.proposals.length somebody
    unfold pending
    rw [Nat.add_mul, Nat.mul_add]
    omega
  obtain ⟨now', le, quiet⟩ := advanceFrom_quiet t _ _ g h s fuel
  intro p hp d hd
  refine Nat.lt_of_not_le fun over => ?_
  have : (max now' d, p) ∈ deadlines (advance g t).1 now' t :=
    mem_deadlines.mpr ⟨hp, d, hd, rfl, Nat.max_le.mpr ⟨le, over⟩⟩
  rw [show (advance g t).1 = (advanceFrom t _ g.last g).1 from rfl,
    (nextTick_none quiet).2] at this
  cases this

/-! ## Nobody else can end it for them: its proposer keeps the standing to -/

/-- The proposer of every open proposal keeps the standing that opened it. -/
def Standing (g : Group) : Prop := ∀ p ∈ g.proposals, keeps g p = true

theorem cleanup_standing (g : Group) : Standing (cleanup g) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact (List.mem_filter.mp hp).2

theorem hush_standing {g : Group} (h : Standing g) (t : Nat) (who : List Ident) :
    Standing (hush g t who).1 := by
  intro q hq
  cases e : who.isEmpty with
  | true =>
    have same : hush g t who = (g, []) := by simp [hush, e]
    rw [same] at hq ⊢; exact h q hq
  | false =>
    unfold hush at hq ⊢
    simp only [e, Bool.false_eq_true, if_false] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have was := h p hp
    unfold keeps at was ⊢
    cases hm : p.mutation.isElect <;> simp only [hm, Bool.false_eq_true, if_false, if_true] at was ⊢
    · exact was
    · simp only [Bool.and_eq_true] at was ⊢
      refine ⟨was.1, List.isEmpty_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx both => ?_)⟩
      simp only [Bool.and_eq_true] at both
      exact List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp was.2) x hx both.1

theorem enact_standing {g : Group} (h : Standing g) (t : Nat) (p : Proposal) :
    Standing (enact g t p).1 := by
  unfold enact
  dsimp only
  split
  · exact hush_standing (cleanup_standing _) _ _
  · intro q hq
    exact h q (List.mem_filter.mp hq).1

theorem enactFull_standing (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening), Standing acc.1 →
      Standing (enactFull t n acc).1 := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ n ih =>
    intro acc h
    unfold enactFull
    split
    · exact h
    · exact ih _ (enact_standing h _ _)

theorem judge_standing (skew : Nat) (g : Group) (t : Nat) :
    Standing (judge skew g t).1 := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact enactFull_standing t g.proposals.length (cleanup g, []) (cleanup_standing g) r hr

theorem advanceFrom_standing (t : Nat) :
    ∀ (n now : Nat) (g : Group), Standing g → Standing (advanceFrom t n now g).1 := by
  intro n
  induction n with
  | zero => intro _ _ h; exact h
  | succ n ih =>
    intro now g h
    unfold advanceFrom
    split
    · exact h
    · rename_i i k next
      refine ih i _ ?_
      rcases nextTick_some next with ⟨who, rfl, _⟩ | ⟨p, rfl, _⟩
      · exact hush_standing h i who
      · exact enactFull_standing i _ _ (enact_standing h i p)

theorem open_proposals_standing (C : Assumptions) (skew : Nat) (chain : List Action) :
    Standing (group C skew chain) := by
  suffices ∀ rev : List Action, Standing (group C skew rev.reverse) by
    simpa using this chain.reverse
  intro rev
  induction rev with
  | nil => intro p hp; cases hp
  | cons a rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = c at ih ⊢
    rw [group_append]
    by_cases come : a.payload.isCome = true
    · obtain ⟨to, key, ha⟩ := is_come come
      rw [step_come _ _ _ _ ha]
      rcases arrive_cases skew (group C skew c) a.time a.signer ⟨some to, key⟩
        with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
      · exact ih
      · exact judge_standing skew _ a.time
    · rw [step_group _ _ _ _ (by simpa using come)]
      exact judge_standing skew _ a.time

/-! ## The laws of taking back -/

/-- When nothing is approved by all, judging only starts and stops waits. -/
theorem judge_of_settled {skew t : Nat} {g : Group} (h : Settled (cleanup g)) :
    (judge skew g t).1 =
      { cleanup g with
        proposals := (cleanup g).proposals.map (mark skew (cleanup g) t) } := by
  unfold judge
  rw [enactFull_none (acc := (cleanup g, [])) h]

/-- Taking a proposal out and dropping what lost its standing commute. -/
theorem cleanup_without (g : Group) (i : Digest) :
    cleanup { g with proposals := g.proposals.filter (·.id != i) } =
      { cleanup g with proposals := (cleanup g).proposals.filter (·.id != i) } := by
  unfold cleanup
  simp only [List.filter_map, List.filter_filter]
  congr 2
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

section
variable (C : Assumptions) {skew : Nat} {judge : Judge} {now : Nat}

/-- Only its proposer takes a proposal back, and only while it is open on the
    group run forward to the action's time: admin or not, nobody else does,
    and a decision whose wait is over by then is not there to take back. -/
theorem taken_back_by_its_proposer {s s' : State} {a : Action} {i : Digest}
    (reach : Reachable C skew judge s) (ok : admit C skew judge now s a = some s')
    (hw : a.payload = .withdraw i) :
    ∃ p ∈ (advance (group C skew (s.chain a.gid)) a.time).1.proposals,
      p.id = i ∧ p.proposer = a.signer ∧ ∀ d, p.due = some d → a.time < d := by
  obtain ⟨adm, _⟩ := (admit_some C).mp ok
  obtain ⟨fresh, _, _, signer, rules, _⟩ := admissible_rules C adm
  have other : a.payload.isCome = false := by rw [hw]; rfl
  simp only [Group.judgedOn, other, Bool.false_eq_true, if_false] at signer rules
  rcases signer with genesis | member
  · rw [hw] at genesis; cases genesis
  unfold membershipOk at rules
  simp only [hw] at rules
  split at rules
  · cases rules
  · rename_i p found
    have mem : p ∈ (advance (group C skew (s.chain a.gid)) a.time).1.proposals :=
      List.mem_of_find?_eq_some found
    have id : p.id = i := by simpa using List.find?_some found
    have own : a.signer = p.proposer := by simpa using rules
    have somebody : 0 < (group C skew (s.chain a.gid)).members.length :=
      List.length_pos_of_mem ((later_advance _ a.time).members _ member)
    exact ⟨p, mem, id, own.symm, advance_leaves_nothing_due
      ((inv_reachable C reach).sound a.gid) somebody fresh p mem⟩

/-- Taking a proposal back is a sign of presence and that one proposal less:
    the group after it is the one the signature alone would leave, without the
    proposal, and its members, admins, settings and place are those the time
    of the action found. -/
theorem taking_back_takes_only_that {s s' : State} {a : Action} {i : Digest}
    (reach : Reachable C skew judge s) (ok : admit C skew judge now s a = some s')
    (hw : a.payload = .withdraw i) :
    let g := group C skew (s.chain a.gid)
    let g' := group C skew (s'.chain a.gid)
    let signed := (g.step (idOf C) skew { a with payload := .present }).group
    g' = { signed with proposals := signed.proposals.filter (·.id != i) } ∧
    g'.members = (advance g a.time).1.members ∧
    g'.admins = (advance g a.time).1.admins ∧
    g'.config = (advance g a.time).1.config ∧
    g'.place = (advance g a.time).1.place := by
  intro g g' signed
  obtain ⟨_, after⟩ := (admit_some C).mp ok
  have chain : s'.chain a.gid = s.chain a.gid ++ [a] := by
    rw [after]; simp [State.append]
  have sound : Sound g := (inv_reachable C reach).sound a.gid
  have ran : Sound (advance g a.time).1 := (later_advance g a.time).sound sound
  have settled : Settled (cleanup (g.ready a)) :=
    cleanup_settled (cleanup_settled (see_settled (advance_settled
      (nothing_stays_approved_by_all C _) a.time) ran a.signer a.time))
  have settled' : Settled (cleanup
      { g.ready a with proposals := (g.ready a).proposals.filter (·.id != i) }) := by
    rw [cleanup_without]
    exact fun p hp => settled p (List.mem_filter.mp hp).1
  have signedAs : signed =
      { (Sovereign.judge skew (g.ready a) a.time).1 with
        last := a.time, coming := [] } := by
    show (g.step (idOf C) skew { a with payload := .present }).group = _
    rw [step_group _ _ _ _ rfl]
    rfl
  have afterAs : g' =
      { (Sovereign.judge skew
          { g.ready a with proposals := (g.ready a).proposals.filter (·.id != i) }
          a.time).1 with last := a.time, coming := [] } := by
    show group C skew (s'.chain a.gid) = _
    rw [chain, group_append, step_group _ _ _ _ (by rw [hw]; rfl)]
    have out : direct (idOf C a) (g.ready a) a =
        { g.ready a with proposals := (g.ready a).proposals.filter (·.id != i) } := by
      unfold direct; simp only [hw]
    rw [out]
  rw [judge_of_settled settled] at signedAs
  rw [judge_of_settled settled', cleanup_without] at afterAs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [afterAs, signedAs]
    simp only [List.filter_map]
    rfl
  all_goals rw [afterAs]; rfl

/-- Once taken back a proposal is gone for good: no later group has it, so no
    approval of it is admitted again, nor a second taking back. -/
theorem taken_back_for_good {s s' t : State} {a : Action} {i : Digest}
    (reach : Reachable C skew judge s) (ok : admit C skew judge now s a = some s')
    (hw : a.payload = .withdraw i) (later : Steps C skew judge s' t) :
    i ∉ (group C skew (t.chain a.gid)).proposals.map Proposal.id ∧
    ∀ now' b, b.gid = a.gid → b.payload = .approve i ∨ b.payload = .withdraw i →
      admit C skew judge now' t b = none := by
  have hi := inv_reachable C reach
  obtain ⟨p, mem, id, _⟩ := taken_back_by_its_proposer C reach ok hw
  obtain ⟨q, hq, kept⟩ := (later_advance _ a.time).proposals p mem
  obtain ⟨b₀, hb₀, eb₀⟩ := hi.ids a.gid q hq
  have named : i = idOf C b₀ := by rw [← id, kept.id, eb₀]
  have after : s' = s.append a := ((admit_some C).mp ok).2
  have chain : s'.chain a.gid = s.chain a.gid ++ [a] := by
    rw [after]; simp [State.append]
  have reach' : Reachable C skew judge s' := by
    have one : Sovereign.step C skew judge s (.admit now a) = s' := by
      simp [Sovereign.step, ok]
    exact one ▸ Steps.tail (.admit now a) reach
  have gone : i ∉ (group C skew (s'.chain a.gid)).proposals.map Proposal.id := by
    rw [(taking_back_takes_only_that C reach ok hw).1]
    intro h
    obtain ⟨r, hr, e⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp hr).2
    simp [e] at this
  have stays : ∀ t, Steps C skew judge s' t →
      i ∉ (group C skew (t.chain a.gid)).proposals.map Proposal.id ∧
        b₀ ∈ t.chain a.gid := by
    intro t h
    induction h with
    | refl => exact ⟨gone, by rw [chain]; exact List.mem_append_left _ hb₀⟩
    | @tail u op run ih =>
      obtain ⟨absent, proposed⟩ := ih
      have grows : b₀ ∈ (Sovereign.step C skew judge u op).chain a.gid :=
        ((step_prefix C skew judge u op).2 a.gid).subset proposed
      refine ⟨?_, grows⟩
      cases op with
      | host e =>
        have same : (Sovereign.step C skew judge u (.host e)).chain a.gid = u.chain a.gid := by
          simp only [Sovereign.step]
          cases h : host C u e with
          | none => rfl
          | some v => obtain ⟨_, rfl⟩ := host_some C h; rfl
        rw [same]; exact absent
      | rotate r =>
        have same : (Sovereign.step C skew judge u (.rotate r)).chain a.gid = u.chain a.gid := by
          simp only [Sovereign.step]
          cases h : rotate C u r with
          | none => rfl
          | some v => obtain ⟨_, rfl⟩ := rotate_some C h; rfl
        rw [same]; exact absent
      | admit n c =>
        simp only [Sovereign.step]
        cases h : admit C skew judge n u c with
        | none => exact absent
        | some v =>
          obtain ⟨_, rfl⟩ := (admit_some C).mp h
          show i ∉ (group C skew ((u.append c).chain a.gid)).proposals.map Proposal.id
          by_cases here : a.gid = c.gid
          · have more : (u.append c).chain a.gid = u.chain a.gid ++ [c] := by
              rw [here]; simp [State.append]
            rw [more, group_append]
            intro found
            rcases List.mem_append.mp ((step_ids _ _ _ _).subset found) with old | new
            · exact absent old
            · have twice : c = b₀ := by
                have e : idOf C c = idOf C b₀ := by
                  rw [← named]; exact (List.mem_singleton.mp new).symm
                exact chain_digest_inj C _ _ e
              have refused := replay_refused C (now := n) u u c a.gid
                (steps_trans C reach' run) (twice ▸ proposed) (.refl _)
              rw [refused] at h
              cases h
          · have same : (u.append c).chain a.gid = u.chain a.gid := by
              simp [State.append, upd, here]
            rw [same]; exact absent
  refine ⟨(stays t later).1, fun now' b hg names => ?_⟩
  rw [admit_none]
  intro adm
  obtain ⟨_, _, _, _, rules, _⟩ := admissible_rules C adm
  have other : b.payload.isCome = false := by
    rcases names with e | e <;> rw [e] <;> rfl
  simp only [Group.judgedOn, other, Bool.false_eq_true, if_false, hg] at rules
  have none : ((advance (group C skew (t.chain a.gid)) b.time).1.see b.signer b.time).proposals.find?
      (·.id == i) = Option.none := by
    refine List.find?_eq_none.mpr fun r hr named' => (stays t later).1 ?_
    obtain ⟨r', hr', k⟩ := (later_advance _ b.time).proposals r hr
    exact List.mem_map.mpr ⟨r', hr', by rw [← k.id]; simpa using named'⟩
  unfold membershipOk at rules
  rcases names with e | e <;> simp only [e, none] at rules <;> cases rules

/-- Whatever proposal is open at a time, its proposer can take it back then,
    by their own action alone: no open proposal is without an end. -/
theorem proposer_can_take_back {s : State} (reach : Reachable C skew judge s)
    {gid : GroupId} {t : Nat} {p : Proposal} (hk : KeyWorks C p.proposer)
    (ht : (group C skew (s.chain gid)).last ≤ t)
    (isOpen : p ∈ (advance (group C skew (s.chain gid)) t).1.proposals) :
    ∃ a s', a.signer = p.proposer ∧ a.gid = gid ∧ a.time = t ∧
      a.payload = .withdraw p.id ∧ admit C skew judge t s a = some s' ∧
      p.id ∉ (group C skew (s'.chain gid)).proposals.map Proposal.id := by
  have hi := inv_reachable C reach
  have ran : Sound (advance (group C skew (s.chain gid)) t).1 :=
    (later_advance _ t).sound (hi.sound gid)
  have standing : keeps (advance (group C skew (s.chain gid)) t).1 p = true :=
    advanceFrom_standing t _ _ _ (open_proposals_standing C skew _) p isOpen
  have member : p.proposer ∈ (advance (group C skew (s.chain gid)) t).1.members := by
    unfold keeps at standing
    split at standing
    · simp only [Bool.and_eq_true] at standing
      exact List.contains_iff_mem.mp standing.1
    · exact ran.admins_members _ (List.contains_iff_mem.mp standing)
  have allowed : ∀ a : Action, a.signer = p.proposer → a.payload = .withdraw p.id →
      membershipOk skew (madeFor s gid)
        ((advance (group C skew (s.chain gid)) t).1.see p.proposer t) a = true := by
    intro a hs hw
    have nd : ((advance (group C skew (s.chain gid)) t).1.proposals.map Proposal.id).Nodup :=
      (later_advance _ t).ids.nodup (hi.ids_nodup gid)
    have found : (advance (group C skew (s.chain gid)) t).1.proposals.find?
        (·.id == p.id) = some p := by
      cases h : (advance (group C skew (s.chain gid)) t).1.proposals.find? (·.id == p.id) with
      | none => exact absurd (List.find?_eq_none.mp h p isOpen) (by simp)
      | some q =>
        have same : q.id = p.id := by simpa using List.find?_some h
        rw [eq_of_id nd (List.mem_of_find?_eq_some h) isOpen same]
    unfold membershipOk
    simp only [hw]
    show (match (advance (group C skew (s.chain gid)) t).1.proposals.find? (·.id == p.id) with
      | Option.none => false
      | some q => a.signer == q.proposer) = true
    rw [found]
    simp [hs]
  obtain ⟨a, s', hs, hg, htime, hw, ok, _⟩ :=
    own_action C hi hk gid t (.withdraw p.id) rfl rfl (fun _ h => by cases h) ht member allowed
  refine ⟨a, s', hs, hg, htime, hw, ok, ?_⟩
  have := (taken_back_for_good C reach ok hw (.refl _)).1
  rwa [hg] at this

end

end KelGroups.Sovereign
