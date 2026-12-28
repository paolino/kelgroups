/-
  KelGroups.Sovereign.Majority — no decision passes on fewer approvals than
  its majority.

  A vote takes effect in one of two ways (`advance_decides`, `judge_decides`):
  a majority of all admins approves it at that moment, or its deadline falls.
  A deadline exists only for a proposal that a majority of those present had
  approved after every recorded action since the wait started
  (`deadline_was_approved`). Between the last recorded action and the deadline
  approvers may go silent; the deadline stands.
-/
import KelGroups.Sovereign.Invariants

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

/-! ## What a majority is made of -/

/-- `V` are distinct voters among `B` who approved `p`, at least a majority of
    `n`. The proposer is one of them only when nobody else is in `A`. -/
structure Majority (n : Nat) (A B : List Ident) (p : Proposal)
    (V : List Ident) : Prop where
  distinct : V.Nodup
  enough : majority n ≤ V.length
  voters : ∀ x ∈ V, x ∈ B
  approved : ∀ x ∈ V, x ∈ p.approvals
  proposer : p.proposer ∈ V → ∀ y ∈ A, y = p.proposer

/-- What the number `majority` returns is at least half. -/
theorem le_twice_majority (n : Nat) : n ≤ 2 * majority n := by
  unfold majority; omega

/-- A majority is at least half of its electorate, each counted once. -/
theorem Majority.half {n : Nat} {A B : List Ident} {p : Proposal} {V : List Ident}
    (m : Majority n A B p V) : n ≤ 2 * V.length :=
  Nat.le_trans (le_twice_majority n) (Nat.mul_le_mul_left 2 m.enough)

theorem majority_of_counted {n : Nat} {A B : List Ident} {p : Proposal}
    (nd : B.Nodup) (h : majority n ≤ counted B p (A.all (· == p.proposer))) :
    ∃ V, Majority n A B p V := by
  refine ⟨B.filter fun x => p.approvals.contains x &&
    (x != p.proposer || A.all (· == p.proposer)),
    nd.sublist List.filter_sublist, h,
    fun x hx => (List.mem_filter.mp hx).1, fun x hx => ?_, fun hp y hy => ?_⟩
  · have := (List.mem_filter.mp hx).2
    rw [Bool.and_eq_true] at this
    exact List.contains_iff_mem.mp this.1
  · have := (List.mem_filter.mp hp).2
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at this
    simpa using List.all_eq_true.mp this.2 y hy

theorem withSay_sublist (g : Group) (m : Mutation) (B : List Ident) :
    (g.withSay m B).Sublist B := by
  unfold Group.withSay
  split
  · split
    · exact List.filter_sublist
    · exact List.Sublist.refl _
  · split
    · exact List.filter_sublist
    · exact List.Sublist.refl _
  · exact List.Sublist.refl _

/-- Passing at once takes the approvals of a majority of all the admins with a
    say, by admins who are present. -/
theorem passesFull_needs {g : Group} {p : Proposal} (s : Sound g)
    (h : passesFull g p = true) :
    p.mutation.isElect = false ∧ g.admins ≠ [] ∧
      ∃ V, Majority (g.withSay p.mutation g.admins).length g.admins
        (g.withSay p.mutation g.presentAdmins) p V := by
  simp only [passesFull, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  have some : g.withSay p.mutation g.admins ≠ [] := by simpa using h.1.2
  refine ⟨h.1.1, fun e => some ?_, ?_⟩
  · exact List.sublist_nil.mp (e ▸ withSay_sublist g p.mutation g.admins)
  exact majority_of_counted
    ((s.admins_nodup.sublist List.filter_sublist).sublist
      (withSay_sublist ..)) h.2

/-- Who is around when `p` is judged among those present: the admins, or for an
    election the members. -/
def Group.around (g : Group) (p : Proposal) : List Ident :=
  if p.mutation.isElect then g.presentMembers else g.presentAdmins

/-- Who votes on `p` among those present. -/
def Group.electorate (g : Group) (p : Proposal) : List Ident :=
  g.withSay p.mutation (g.around p)

/-- Passing among those present takes the approvals of a majority of those who
    vote: of the admins, or for an election of the members while no admin is
    present. -/
theorem passesPresent_needs {g : Group} {p : Proposal} (s : Sound g)
    (h : passesPresent g p = true) :
    (p.mutation.isElect = true → g.presentAdmins = []) ∧
      g.electorate p ≠ [] ∧
      ∃ V, Majority (g.electorate p).length (g.around p)
        (g.electorate p) p V := by
  have of : ∀ A B : List Ident, B.Nodup →
      reaches B (A.all (· == p.proposer)) p = true →
      B ≠ [] ∧ ∃ V, Majority B.length A B p V := by
    intro A B nd hr
    simp only [reaches, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hr
    exact ⟨by simpa using hr.1, majority_of_counted nd hr.2⟩
  unfold passesPresent at h
  unfold Group.electorate Group.around
  cases he : p.mutation.isElect
  · rw [he] at h
    simp only [Bool.false_eq_true, if_false] at h ⊢
    exact ⟨False.elim, of _ _
      ((s.admins_nodup.sublist List.filter_sublist).sublist
        (withSay_sublist ..)) h⟩
  · rw [he] at h
    have all : g.withSay p.mutation g.presentMembers = g.presentMembers := by
      cases hm : p.mutation <;> rw [hm] at he <;> first | rfl | cases he
    simp only [if_true, Bool.and_eq_true] at h ⊢
    rw [all]
    exact ⟨fun _ => by simpa using h.1,
      of _ _ (s.members_nodup.sublist List.filter_sublist) h.2⟩

/-! ## The admin concerned -/

/-- With three or more admins, a removal or a revocation of one of them passes,
    at once or among those present, only with an approval from a present admin
    other than the one concerned; and that admin is not the proposer unless no
    other admin is present. -/
theorem admin_concerned_cannot_decide {g : Group} {p : Proposal} {x : Ident}
    (s : Sound g) (three : 3 ≤ g.admins.length)
    (about : p.mutation = .remove x ∨ p.mutation = .revoke x)
    (h : passesFull g p = true ∨ passesPresent g p = true) :
    ∃ v ∈ g.presentAdmins, v ≠ x ∧ v ∈ p.approvals ∧
      (v = p.proposer → ∀ y ∈ g.presentAdmins, y = p.proposer) := by
  have notElect : p.mutation.isElect = false := by
    rcases about with e | e <;> rw [e] <;> rfl
  have without : ∀ B : List Ident, g.withSay p.mutation B = B.filter (· != x) := by
    intro B
    rcases about with e | e <;> simp [Group.withSay, e, three]
  have two : ∀ B : List Ident, B.Nodup → B.length - 1 ≤ (B.filter (· != x)).length := by
    intro B nd
    induction B with
    | nil => simp
    | cons b B ih =>
      rw [List.nodup_cons] at nd
      by_cases hb : b = x
      · subst hb
        have : B.filter (· != b) = B := List.filter_eq_self.mpr fun y hy => by
          simp only [bne_iff_ne, ne_eq]; rintro rfl; exact nd.1 hy
        simp [this]
      · have := ih nd.2
        simp [hb]; omega
  rcases h with h | h
  · obtain ⟨_, _, V, m⟩ := passesFull_needs s h
    rw [without, without] at m
    have := two g.admins s.admins_nodup
    have : 0 < V.length := by
      have := m.enough; unfold majority at this; omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos this
    have hB := List.mem_filter.mp (m.voters v hv)
    refine ⟨v, hB.1, by simpa using hB.2, m.approved v hv, fun e y hy => ?_⟩
    exact m.proposer (e ▸ hv) y (List.mem_filter.mp hy).1
  · obtain ⟨_, ne, V, m⟩ := passesPresent_needs s h
    have around : g.around p = g.presentAdmins := by simp [Group.around, notElect]
    have voters : g.electorate p = g.presentAdmins.filter (· != x) := by
      rw [Group.electorate, around, without]
    rw [voters] at m ne
    rw [around] at m
    have : 0 < V.length := by
      have := m.enough
      have := List.length_pos_iff.mpr ne
      unfold majority at *; omega
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos this
    have hB := List.mem_filter.mp (m.voters v hv)
    exact ⟨v, hB.1, by simpa using hB.2, m.approved v hv,
      fun e y hy => m.proposer (e ▸ hv) y hy⟩

/-! ## The only ways a vote takes effect -/

/-- `h` comes from `g` by members going silent and by votes taking effect, each
    of which either passes with a majority of all admins at that moment or is
    one that `due` allows. -/
inductive Decides (due : Proposal → Prop) : Group → Group → Prop
  | refl (g : Group) : Decides due g g
  | silence {g h : Group} (i : Nat) (who : List Ident) :
      Decides due (hush g i who).1 h → Decides due g h
  | vote {g h : Group} (i : Nat) (p : Proposal) : p ∈ g.proposals →
      passesFull g p = true ∨ due p → Decides due (enact g i p).1 h →
      Decides due g h

theorem Decides.trans {due : Proposal → Prop} {g h k : Group}
    (a : Decides due g h) (b : Decides due h k) : Decides due g k := by
  induction a with
  | refl => exact b
  | silence i who _ ih => exact .silence i who (ih b)
  | vote i p hp hw _ ih => exact .vote i p hp hw (ih b)

theorem enactFull_decides (due : Proposal → Prop) (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening),
      Decides due acc.1 (enactFull t n acc).1 := by
  intro n
  induction n with
  | zero => intro acc; exact .refl _
  | succ n ih =>
    intro acc
    unfold enactFull
    split
    · exact .refl _
    · rename_i p hp
      exact .vote t p (List.mem_of_find?_eq_some hp)
        (.inl (List.find?_some hp :))
        (ih ((enact acc.1 t p).1, acc.2 ++ (enact acc.1 t p).2))

/-- A deadline recorded in `g₀` that has fallen by `t`. -/
def Fallen (g₀ : Group) (t : Nat) (p : Proposal) : Prop :=
  ∃ q ∈ g₀.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
    ∃ d, q.due = some d ∧ d ≤ t

theorem advanceFrom_decides (g₀ : Group) (t : Nat) :
    ∀ (n now : Nat) (g : Group), Later g₀ g →
      Decides (Fallen g₀ t) g (advanceFrom t n now g).1 := by
  intro n
  induction n with
  | zero => intro _ g _; exact .refl g
  | succ n ih =>
    intro now g later
    unfold advanceFrom
    split
    · exact .refl g
    · rename_i i k hk
      have rest := ih i _ (later.trans (later_tick hk))
      rcases nextTick_some hk with ⟨who, rfl, _⟩ | ⟨p, rfl, hp⟩
      · exact .silence i who rest
      · obtain ⟨hm, d, hd, hi, hle⟩ := mem_deadlines.mp hp
        obtain ⟨q, hq, kept⟩ := later.proposals p hm
        refine .vote i p hm (.inr ⟨q, hq, kept.id.symm, kept.mutation.symm,
          d, by rw [← kept.due]; exact hd, ?_⟩)
          ((enactFull_decides _ i _ _).trans rest)
        exact Nat.le_trans (hi ▸ Nat.le_max_right _ _) hle

/-- While time passes, a vote takes effect only with a majority of all admins
    or because its recorded deadline has fallen. -/
theorem advance_decides (g : Group) (t : Nat) :
    Decides (Fallen g t) g (advance g t).1 :=
  advanceFrom_decides g t _ _ g (.refl g)

/-- Right after an action, a vote takes effect only with a majority of all
    admins. -/
theorem judge_decides (g : Group) (t : Nat) :
    Decides (fun _ => False) (cleanup g)
      (enactFull t g.proposals.length (cleanup g, [])).1 :=
  enactFull_decides _ t _ (cleanup g, [])

/-! ## A deadline means approval, kept -/

theorem direct_due {id : Digest} {g : Group} {a : Action} {q : Proposal}
    (h : q ∈ (direct id g a).proposals) :
    q.due = Option.none ∨
      ∃ p ∈ g.proposals, p.id = q.id ∧ p.mutation = q.mutation ∧
        p.due = q.due := by
  have old : q ∈ g.proposals → q.due = Option.none ∨
      ∃ p ∈ g.proposals, p.id = q.id ∧ p.mutation = q.mutation ∧
        p.due = q.due := fun h => .inr ⟨q, h, rfl, rfl, rfl⟩
  unfold direct at h
  cases hp : a.payload <;> simp only [hp] at h
  case propose m =>
    rcases List.mem_append.mp h with h | h
    · exact old h
    · simp at h; subst h; exact .inl rfl
  case approve i =>
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
    refine .inr ⟨p, hm, ?_⟩
    split <;> exact ⟨rfl, rfl, rfl⟩
  case withdraw i => exact old (List.mem_filter.mp h).1
  all_goals exact old h

/-- After an action is judged, a proposal has a deadline exactly when a
    majority of those present approve it. -/
theorem judge_judged (skew : Nat) (g : Group) (t : Nat) :
    ∀ p ∈ (judge skew g t).1.proposals,
      p.due.isSome = passesPresent (judge skew g t).1 p := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  show (if _ then some _ else Option.none).isSome = passesPresent _ q
  split
  · rename_i h; exact h.symm
  · rename_i h; exact (Bool.not_eq_true _ ▸ h).symm

/-- In a recorded group, a proposal has a deadline exactly when a majority of
    those present approve it. -/
theorem judged (skew : Nat) (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals,
      p.due.isSome = passesPresent (group C skew chain) p := by
  suffices ∀ rev : List Action, ∀ p ∈ (group C skew rev.reverse).proposals,
      p.due.isSome = passesPresent (group C skew rev.reverse) p by
    simpa using this chain.reverse
  intro rev
  induction rev with
  | nil => intro p hp; cases hp
  | cons a rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = c at ih ⊢
    intro p hp
    rw [group_append] at hp ⊢
    by_cases come : a.payload.isCome = true
    · obtain ⟨to, key, ha⟩ := is_come come
      rw [step_come _ _ _ _ ha] at hp ⊢
      rcases arrive_cases skew (group C skew c) a.time a.signer ⟨some to, key⟩
        with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hp ⊢
      · exact ih p hp
      · exact judge_judged skew _ _ p hp
    · rw [step_group _ _ _ _ (by simpa using come)] at hp ⊢
      exact judge_judged skew _ _ p hp

/-- A deadline was set by a recorded action `b`, `wait` and `skew` after it,
    and every recorded action since left it standing. -/
theorem waited (skew : Nat) (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals, ∀ d, p.due = some d →
      ∃ pre b post, chain = pre ++ b :: post ∧
        d = b.time + skew + (group C skew (pre ++ [b])).config.wait ∧
        ∀ l r, post = l ++ r →
          ∃ q ∈ (group C skew (pre ++ b :: l)).proposals,
            q.id = p.id ∧ q.mutation = p.mutation ∧ q.due = some d := by
  suffices ∀ rev : List Action,
      ∀ p ∈ (group C skew rev.reverse).proposals, ∀ d, p.due = some d →
        ∃ pre b post, rev.reverse = pre ++ b :: post ∧
          d = b.time + skew + (group C skew (pre ++ [b])).config.wait ∧
          ∀ l r, post = l ++ r →
            ∃ q ∈ (group C skew (pre ++ b :: l)).proposals,
              q.id = p.id ∧ q.mutation = p.mutation ∧ q.due = some d by
    simpa using this chain.reverse
  intro rev
  induction rev with
  | nil => intro p hp; cases hp
  | cons a rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = c at ih ⊢
    intro p hp d hd
    have here : p ∈ (group C skew (c ++ [a])).proposals := hp
    by_cases come : a.payload.isCome = true
    · obtain ⟨to, key, ha⟩ := is_come come
      rw [group_append, step_come _ _ _ _ ha] at hp
      rcases arrive_cases skew (group C skew c) a.time a.signer ⟨some to, key⟩
        with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hp
      · obtain ⟨pre, b, post, hc, hdl, since⟩ := ih p hp d hd
        refine ⟨pre, b, post ++ [a], by rw [hc]; simp, hdl, fun l r hlr => ?_⟩
        rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
        · have hl : pre ++ b :: l = c ++ [a] := by
            rw [List.append_nil] at hlr; rw [← hlr, hc]; simp
          rw [hl]
          exact ⟨p, here, rfl, rfl, hd⟩
        · have : post = l ++ r' := by
            rw [List.concat_eq_append, ← List.append_assoc] at hlr
            exact (List.append_inj' hlr rfl).1
          exact since l r' this
      -- the arrival: every wait starts here
      refine ⟨c, a, [], rfl, ?_, fun l r hlr => ?_⟩
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        have later := judge_later
          ((group C skew c).landed a.time ⟨some to, key⟩) a.time
        obtain ⟨p'', hp'', kept⟩ := later.proposals p' hp'
        have fresh : p'.due = Option.none := by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp''
          exact kept.due
        change (if _ then some (p'.due.getD _) else Option.none) = some d at hd
        rw [fresh] at hd
        rw [group_append, step_come _ _ _ _ ha, e]
        split at hd
        · exact (by simpa using hd : _ = d).symm
        · cases hd
      · have hl : l = [] := (List.append_eq_nil_iff.mp hlr.symm).1
        subst hl
        exact ⟨p, here, rfl, rfl, hd⟩
    have other : a.payload.isCome = false := by simpa using come
    rw [group_append, step_group _ _ _ _ other] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    have later := judge_later
      (direct (idOf C a) ((group C skew c).ready a) a) a.time
    obtain ⟨p'', hp'', kept⟩ := later.proposals p' hp'
    change (if _ then some (p'.due.getD _) else Option.none) = some d at hd
    split at hd
    · cases hdue : p'.due with
      | some d' =>
        rw [hdue] at hd
        have hd' : d' = d := by simpa using hd
        subst hd'
        have h'' : p''.due = some d' := by rw [← kept.due]; exact hdue
        rcases direct_due hp'' with none | ⟨p₁, hp₁, e₁, m₁, u₁⟩
        · rw [none] at h''; cases h''
        obtain ⟨p₀, hp₀, k₀⟩ := (later_ready (group C skew c) a).proposals p₁ hp₁
        have ids : p₀.id = p'.id := by rw [← k₀.id, e₁, ← kept.id]
        have muts : p₀.mutation = p'.mutation := by
          rw [← k₀.mutation, m₁, ← kept.mutation]
        obtain ⟨pre, b, post, hc, hdl, since⟩ :=
          ih p₀ hp₀ d' (by rw [← k₀.due, u₁]; exact h'')
        refine ⟨pre, b, post ++ [a], by rw [hc]; simp, hdl, fun l r hlr => ?_⟩
        rcases List.eq_nil_or_concat r with rfl | ⟨r', x, rfl⟩
        · have hl : pre ++ b :: l = c ++ [a] := by
            rw [List.append_nil] at hlr; rw [← hlr, hc]; simp
          rw [hl]
          exact ⟨_, here, rfl, rfl, by
            show (if _ then some (p'.due.getD _) else Option.none) = some d'
            rw [if_pos (by assumption), hdue]; rfl⟩
        · have : post = l ++ r' := by
            rw [List.concat_eq_append, ← List.append_assoc] at hlr
            exact (List.append_inj' hlr rfl).1
          obtain ⟨q, hq, i, m, u⟩ := since l r' this
          exact ⟨q, hq, i.trans ids, m.trans muts, u⟩
      | none =>
        rw [hdue] at hd
        refine ⟨c, a, [], rfl, ?_, fun l r hlr => ?_⟩
        · rw [group_append, step_group _ _ _ _ other]
          simpa using hd.symm
        · have hl : l = [] := (List.append_eq_nil_iff.mp hlr.symm).1
          subst hl
          exact ⟨_, here, rfl, rfl, by
            show (if _ then some (p'.due.getD _) else Option.none) = some d
            rw [if_pos (by assumption), hdue]; exact hd⟩
    · cases hd

/-- A proposal with a deadline was approved by a majority of those present
    after the action that started its wait and after every action since. -/
theorem deadline_was_approved (skew : Nat) (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals, ∀ d, p.due = some d →
      ∃ pre b post, chain = pre ++ b :: post ∧
        d = b.time + skew + (group C skew (pre ++ [b])).config.wait ∧
        ∀ l r, post = l ++ r →
          ∃ q ∈ (group C skew (pre ++ b :: l)).proposals,
            q.id = p.id ∧ q.mutation = p.mutation ∧
            passesPresent (group C skew (pre ++ b :: l)) q = true := by
  intro p hp d hd
  obtain ⟨pre, b, post, hc, hdl, since⟩ := waited C skew chain p hp d hd
  refine ⟨pre, b, post, hc, hdl, fun l r hlr => ?_⟩
  obtain ⟨q, hq, i, m, u⟩ := since l r hlr
  refine ⟨q, hq, i, m, ?_⟩
  rw [← judged C skew _ q hq, u]; rfl

/-! ## A standing wait is not started again -/

theorem direct_old {id : Digest} {g : Group} {a : Action} {q : Proposal}
    (h : q ∈ (direct id g a).proposals) :
    q.id = id ∨ ∃ p ∈ g.proposals, p.id = q.id ∧ p.due = q.due := by
  have old : q ∈ g.proposals → q.id = id ∨
      ∃ p ∈ g.proposals, p.id = q.id ∧ p.due = q.due :=
    fun h => .inr ⟨q, h, rfl, rfl⟩
  unfold direct at h
  cases hp : a.payload <;> simp only [hp] at h
  case propose m =>
    rcases List.mem_append.mp h with h | h
    · exact old h
    · simp at h; subst h; exact .inl rfl
  case approve i =>
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
    refine .inr ⟨p, hm, ?_⟩
    split <;> exact ⟨rfl, rfl⟩
  case withdraw i => exact old (List.mem_filter.mp h).1
  all_goals exact old h

/-- Two proposals of a list whose ids are distinct, with the same id, are one. -/
theorem eq_of_id {l : List Proposal} (nd : (l.map Proposal.id).Nodup)
    {p q : Proposal} (hp : p ∈ l) (hq : q ∈ l) (e : p.id = q.id) : p = q := by
  induction l with
  | nil => cases hp
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with h₁ | h₁ <;> rcases List.mem_cons.mp hq with h₂ | h₂
    · rw [h₁, h₂]
    · subst h₁; exact absurd (e ▸ List.mem_map_of_mem h₂) nd.1
    · subst h₂; exact absurd (e ▸ List.mem_map_of_mem h₁) nd.1
    · exact ih nd.2 h₁ h₂

/-- A proposal still open and still approved by a majority of those present
    keeps the deadline it had before the action, whatever the action changed,
    the settings included. The one exception is the coming that brings the
    group to another server: there every wait starts again. -/
theorem deadline_kept {skew : Nat} {judge : Judge} {now : Nat} {s s' : State}
    {a : Action} (reach : Reachable C skew judge s)
    (h : admit C skew judge now s a = some s')
    (stays : (group C skew (s.chain a.gid)).arrivesWith a = false)
    {p q : Proposal} (hp : p ∈ (group C skew (s.chain a.gid)).proposals)
    (hq : q ∈ (group C skew (s'.chain a.gid)).proposals) (same : q.id = p.id)
    {d : Nat} (had : p.due = some d) (still : q.due.isSome) : q.due = some d := by
  have hi := inv_reachable C reach
  have hi' := inv_step C (judge := judge) hi (.admit now a)
  simp only [step, h, Option.getD_some] at hi'
  obtain ⟨_, rfl⟩ := (admit_some C).mp h
  have chain : (s.append a).chain a.gid = s.chain a.gid ++ [a] := by
    simp [State.append]
  have nd' := hi'.ids_nodup a.gid
  rw [chain] at hq nd'
  rw [group_append] at hq
  generalize hg : group C skew (s.chain a.gid) = g at hp hq stays
  have nd : (g.proposals.map Proposal.id).Nodup := hg ▸ hi.ids_nodup a.gid
  have fresh : p.id ≠ idOf C a := by
    intro e
    obtain ⟨b, hb, eb⟩ := hi.ids a.gid p (hg ▸ hp)
    have ab : a = b := chain_digest_inj C a b (e.symm.trans eb)
    have twice := hi'.chain_line a.gid
    rw [chain] at twice
    have := (Line.props (chain_digest_inj C) twice).1
    exact (List.nodup_append.mp this).2.2 b hb a (by simp) ab.symm
  by_cases come : a.payload.isCome = true
  · obtain ⟨to, key, ha⟩ := is_come come
    rw [step_come _ _ _ _ ha] at hq
    have short : g.brings a.signer ⟨some to, key⟩ = false := by
      simpa [Group.arrivesWith, ha] using stays
    rcases arrive_cases skew g a.time a.signer ⟨some to, key⟩
      with ⟨_, e⟩ | ⟨brought, _⟩
    · rw [e] at hq
      have : q = p := eq_of_id nd hq hp same
      rw [this, had]
    · rw [short] at brought; cases brought
  have other : a.payload.isCome = false := by simpa using come
  rw [step_group _ _ _ _ other] at hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  have due : q'.due = some d := by
    have later := judge_later
      (direct (idOf C a) (g.ready a) a) a.time
    obtain ⟨q'', hq'', kept⟩ := later.proposals q' hq'
    have id'' : q''.id = p.id := kept.id.symm.trans same
    rcases direct_old hq'' with new | ⟨p₁, hp₁, e₁, u₁⟩
    · exact absurd (id''.symm.trans new) fresh
    obtain ⟨p₀, hp₀, k₀⟩ := (later_ready g a).proposals p₁ hp₁
    have : p₀ = p := eq_of_id nd hp₀ hp (k₀.id.symm.trans (e₁.trans id''))
    rw [kept.due, ← u₁, k₀.due, this, had]
  change (if _ then some (q'.due.getD _) else Option.none).isSome at still
  show (if _ then some (q'.due.getD _) else Option.none) = some d
  split
  · rw [due]; rfl
  · rename_i no; rw [if_neg no] at still; cases still

end KelGroups.Sovereign
