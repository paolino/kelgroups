/-
  KelGroups.Sovereign.Majority — no decision passes on fewer approvals than
  its majority.

  A vote takes effect in one of two ways (`advance_decides`, `judge_decides`):
  a majority of all admins approves it at that moment, or its deadline falls.
  A deadline exists only for a proposal that a majority of those present had
  approved at the instant the wait started, a recorded action or a silence or
  deadline between actions, and after every recorded action since
  (`deadline_was_approved`). Approvers may go silent afterwards; the deadline
  stands until an action is judged.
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

/-- `h` comes from `g` by members going silent, by waits starting and by votes
    taking effect, each of which either passes with a majority of all admins at
    that moment or is one that `due` allows. -/
inductive Decides (skew : Nat) (due : Proposal → Prop) : Group → Group → Prop
  | refl (g : Group) : Decides skew due g g
  | silence {g h : Group} (i : Nat) (who : List Ident) :
      Decides skew due (hush g i who).1 h → Decides skew due g h
  | wait {g h : Group} (i : Nat) :
      Decides skew due (start skew g i) h → Decides skew due g h
  | vote {g h : Group} (i : Nat) (p : Proposal) : p ∈ g.proposals →
      passesFull g p = true ∨ due p → Decides skew due (enact g i p).1 h →
      Decides skew due g h

theorem Decides.trans {skew : Nat} {due : Proposal → Prop} {g h k : Group}
    (a : Decides skew due g h) (b : Decides skew due h k) :
    Decides skew due g k := by
  induction a with
  | refl => exact b
  | silence i who _ ih => exact .silence i who (ih b)
  | wait i _ ih => exact .wait i (ih b)
  | vote i p hp hw _ ih => exact .vote i p hp hw (ih b)

theorem enactFull_decides (skew : Nat) (due : Proposal → Prop) (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening),
      Decides skew due acc.1 (enactFull t n acc).1 := by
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

/-! ## The instants time passes through -/

/-- `h` is the group that time passing from `g` towards `t` makes at the instant
    `s`: `g` itself at its last recorded time, then one instant after another. -/
inductive Instant (skew t : Nat) (g : Group) : Nat → Group → Prop
  | first : Instant skew t g g.last g
  | next {now i : Nat} {h : Group} {k : Tick} : Instant skew t g now h →
      nextTick h now t = some (i, k) → Instant skew t g i (tick skew h i k).1

/-- Where the deadline `d` of `p` comes from, seen from `g`: `g` records it, or it
    started at an instant of the time passing since, at which `p` passed among
    those present. -/
def Origin (skew : Nat) (g : Group) (t : Nat) (p : Proposal) (d : Nat) : Prop :=
  (∃ q ∈ g.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧ q.due = some d) ∨
  ∃ s h, Instant skew t g s h ∧ s ≤ t ∧ d = s + skew + h.config.wait ∧
    ∃ q ∈ h.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
      q.due = some d ∧ passesPresent h q = true

/-- A wait of `p` that has fallen by `t`. -/
def Fallen (skew : Nat) (g : Group) (t : Nat) (p : Proposal) : Prop :=
  ∃ d, p.due = some d ∧ d ≤ t ∧ Origin skew g t p d

/-- Every wait under way at an instant has an origin. -/
theorem origin_tick {skew t now i : Nat} {g h : Group} {k : Tick}
    (at_ : Instant skew t g now h) (next : nextTick h now t = some (i, k))
    (all : ∀ p ∈ h.proposals, ∀ d, p.due = some d → Origin skew g t p d) :
    ∀ q ∈ (tick skew h i k).1.proposals, ∀ d, q.due = some d →
      Origin skew g t q d := by
  intro q hq d hd
  obtain ⟨p, hp, e⟩ := mem_start hq
  obtain ⟨p₀, hp₀, kept⟩ := (later_settle (t := t) next).proposals p hp
  cases had : p.due with
  | some d' =>
    rw [had] at e
    simp only [Option.isSome_some, if_true] at e
    subst e
    rcases all p₀ hp₀ d (by rw [← kept.due]; exact hd) with
      ⟨r, hr, i₁, m₁, u₁⟩ | ⟨s, h', inst, hs, hdl, r, hr, i₁, m₁, u₁, pass⟩
    · exact .inl ⟨r, hr, i₁.trans kept.id.symm, m₁.trans kept.mutation.symm, u₁⟩
    · exact .inr ⟨s, h', inst, hs, hdl, r, hr, i₁.trans kept.id.symm,
        m₁.trans kept.mutation.symm, u₁, pass⟩
  | none =>
    rw [had] at e
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at e
    have due : q.due = if passesPresent (settle h i k).1 p then
        some (p.due.getD (i + skew + (settle h i k).1.config.wait))
        else Option.none := by rw [e]; rfl
    rw [hd, had] at due
    split at due
    · rename_i pass
      refine .inr ⟨i, _, .next at_ next, nextTick_le next, ?_, q, hq, rfl, rfl, hd, ?_⟩
      · exact Option.some.inj due
      · rw [e]; exact pass
    · cases due

theorem advanceFrom_decides (skew : Nat) (g₀ : Group) (t : Nat) :
    ∀ (n now : Nat) (g : Group), Instant skew t g₀ now g →
      (∀ p ∈ g.proposals, ∀ d, p.due = some d → Origin skew g₀ t p d) →
      Decides skew (Fallen skew g₀ t) g (advanceFrom skew t n now g).1 := by
  intro n
  induction n with
  | zero => intro _ g _ _; exact .refl g
  | succ n ih =>
    intro now g inst all
    unfold advanceFrom
    split
    · exact .refl g
    · rename_i i k hk
      have rest := ih i _ (.next inst hk) (origin_tick inst hk all)
      rcases nextTick_some hk with ⟨who, rfl, _⟩ | ⟨p, rfl, hp⟩
      · exact .silence i who (.wait i rest)
      · obtain ⟨hm, d, hd, hi, hle⟩ := mem_deadlines.mp hp
        refine .vote i p hm (.inr ⟨d, hd, ?_, all p hm d hd⟩)
          ((enactFull_decides skew _ i _ _).trans (.wait i rest))
        exact Nat.le_trans (hi ▸ Nat.le_max_right _ _) hle

/-- While time passes, a vote takes effect only with a majority of all admins
    or because a wait has ended: one recorded, or one started at an instant at
    which the proposal passed among those present. -/
theorem advance_decides (skew : Nat) (g : Group) (t : Nat) :
    Decides skew (Fallen skew g t) g (advance skew g t).1 :=
  advanceFrom_decides skew g t _ _ g .first
    fun p hp d hd => .inl ⟨p, hp, rfl, rfl, hd⟩

/-- Right after an action, a vote takes effect only with a majority of all
    admins. -/
theorem judge_decides (skew : Nat) (g : Group) (t : Nat) :
    Decides skew (fun _ => False) (cleanup g)
      (enactFull t g.proposals.length (cleanup g, [])).1 :=
  enactFull_decides skew _ t _ (cleanup g, [])

/-! ## A deadline means approval, kept -/

/-- Each wait under way after time has passed has an origin. -/
theorem advance_origin (skew : Nat) (g : Group) (t : Nat) :
    ∀ p ∈ (advance skew g t).1.proposals, ∀ d, p.due = some d →
      Origin skew g t p d := by
  have walk : ∀ (n now : Nat) (h : Group), Instant skew t g now h →
      (∀ p ∈ h.proposals, ∀ d, p.due = some d → Origin skew g t p d) →
      ∀ p ∈ (advanceFrom skew t n now h).1.proposals, ∀ d, p.due = some d →
        Origin skew g t p d := by
    intro n
    induction n with
    | zero => intro _ _ _ all; exact all
    | succ n ih =>
      intro now h inst all
      unfold advanceFrom
      split
      · exact all
      · rename_i i k hk
        exact ih i _ (.next inst hk) (origin_tick inst hk all)
  exact walk _ _ g .first fun p hp d hd => .inl ⟨p, hp, rfl, rfl, hd⟩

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
  all_goals exact old h

/-- In a recorded group, a proposal has a deadline exactly when a majority of
    those present approve it. -/
theorem judged (skew : Nat) (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals,
      p.due.isSome = passesPresent (group C skew chain) p := by
  have of : ∀ (g : Group) (a : Action),
      ∀ p ∈ (g.step (idOf C) skew a).group.proposals,
        p.due.isSome = passesPresent (g.step (idOf C) skew a).group p := by
    intro g a p hp
    rw [step_group] at hp ⊢
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    show (if _ then some _ else Option.none).isSome = passesPresent _ q
    split
    · rename_i h; exact h.symm
    · rename_i h; exact (Bool.not_eq_true _ ▸ h).symm
  intro p hp
  rcases List.eq_nil_or_concat chain with rfl | ⟨c, a, rfl⟩
  · cases hp
  · rw [List.concat_eq_append, group_append] at hp ⊢
    exact of _ a p hp

/-- With the recorded action `b` after `pre`, the group at the instant `s`: the one
    the action leaves, or one that time passing up to it went through. -/
def Began (skew : Nat) (pre : List Action) (b : Action) (s : Nat) (h : Group) : Prop :=
  (s = b.time ∧ h = group C skew (pre ++ [b])) ∨
    Instant skew b.time (group C skew pre) s h

/-- A deadline started at an instant `s` of the recorded history, `wait` and
    `skew` before it, with a majority of those present then, and every recorded
    action since left it standing. -/
theorem waited (skew : Nat) (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals, ∀ d, p.due = some d →
      ∃ pre b post s h, chain = pre ++ b :: post ∧ Began C skew pre b s h ∧
        s ≤ b.time ∧ d = s + skew + h.config.wait ∧
        (∃ q ∈ h.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
          passesPresent h q = true) ∧
        ∀ l r, post = l ++ r →
          ∃ q ∈ (group C skew (pre ++ b :: l)).proposals,
            q.id = p.id ∧ q.mutation = p.mutation ∧ q.due = some d := by
  suffices ∀ rev : List Action,
      ∀ p ∈ (group C skew rev.reverse).proposals, ∀ d, p.due = some d →
        ∃ pre b post s h, rev.reverse = pre ++ b :: post ∧ Began C skew pre b s h ∧
          s ≤ b.time ∧ d = s + skew + h.config.wait ∧
          (∃ q ∈ h.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
            passesPresent h q = true) ∧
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
    have passes : passesPresent (group C skew (c ++ [a])) p = true := by
      rw [← judged C skew _ p here, hd]; rfl
    rw [group_append, step_group] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    have later := judge_later
      (direct (idOf C a) ((group C skew c).ready skew a) a) a.time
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
        have ready : (group C skew c).ready skew a =
            cleanup ((advance skew (group C skew c) a.time).1.see a.signer a.time) := rfl
        rw [ready] at hp₁
        obtain ⟨p₂, hp₂, k₂⟩ := ((later_see _ _ _).trans (later_cleanup _)).proposals p₁ hp₁
        have due₂ : p₂.due = some d' := by rw [← k₂.due, u₁]; exact h''
        have ids : p₂.id = p'.id := by rw [← k₂.id, e₁, ← kept.id]
        have muts : p₂.mutation = p'.mutation := by
          rw [← k₂.mutation, m₁, ← kept.mutation]
        have walked : Origin skew (group C skew c) a.time p₂ d' :=
          advance_origin skew (group C skew c) a.time p₂ hp₂ d' due₂
        rcases walked with ⟨p₀, hp₀, i₀, m₀, u₀⟩ | ⟨s, h, inst, hs, hdl, q₀, hq₀, i₀, m₀, u₀, pass⟩
        · obtain ⟨pre, b, post, s, h, hc, began, hs, hdl, ⟨q₁, hq₁, i₁, mu₁, pass⟩, since⟩ :=
            ih p₀ hp₀ d' u₀
          have id₀ := i₀.trans ids
          have mu₀ := m₀.trans muts
          refine ⟨pre, b, post ++ [a], s, h, by rw [hc]; simp, began, hs, hdl,
            ⟨q₁, hq₁, i₁.trans id₀, mu₁.trans mu₀, pass⟩, fun l r hlr => ?_⟩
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
            exact ⟨q, hq, i.trans id₀, m.trans mu₀, u⟩
        · refine ⟨c, a, [], s, h, rfl, .inr inst, hs, hdl,
            ⟨q₀, hq₀, i₀.trans ids, m₀.trans muts, pass⟩, fun l r hlr => ?_⟩
          have hl : l = [] := (List.append_eq_nil_iff.mp hlr.symm).1
          subst hl
          exact ⟨_, here, rfl, rfl, by
            show (if _ then some (p'.due.getD _) else Option.none) = some d'
            rw [if_pos (by assumption), hdue]; rfl⟩
      | none =>
        rw [hdue] at hd
        refine ⟨c, a, [], a.time, group C skew (c ++ [a]), rfl, .inl ⟨rfl, rfl⟩,
          Nat.le_refl _, ?_, ⟨_, here, rfl, rfl, passes⟩, fun l r hlr => ?_⟩
        · rw [group_append, step_group]
          simpa using hd.symm
        · have hl : l = [] := (List.append_eq_nil_iff.mp hlr.symm).1
          subst hl
          exact ⟨_, here, rfl, rfl, by
            show (if _ then some (p'.due.getD _) else Option.none) = some d
            rw [if_pos (by assumption), hdue]; exact hd⟩
    · cases hd

/-- A proposal with a deadline was approved by a majority of those present at
    the instant that started its wait and after every recorded action since. -/
theorem deadline_was_approved (skew : Nat) (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals, ∀ d, p.due = some d →
      ∃ pre b post s h, chain = pre ++ b :: post ∧ Began C skew pre b s h ∧
        s ≤ b.time ∧ d = s + skew + h.config.wait ∧
        (∃ q ∈ h.proposals, q.id = p.id ∧ q.mutation = p.mutation ∧
          passesPresent h q = true) ∧
        ∀ l r, post = l ++ r →
          ∃ q ∈ (group C skew (pre ++ b :: l)).proposals,
            q.id = p.id ∧ q.mutation = p.mutation ∧
            passesPresent (group C skew (pre ++ b :: l)) q = true := by
  intro p hp d hd
  obtain ⟨pre, b, post, s, h, hc, began, hs, hdl, at_, since⟩ :=
    waited C skew chain p hp d hd
  refine ⟨pre, b, post, s, h, hc, began, hs, hdl, at_, fun l r hlr => ?_⟩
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
    the settings included. -/
theorem deadline_kept {skew : Nat} {judge : Judge} {now : Nat} {s s' : State}
    {a : Action} (reach : Reachable C skew judge s)
    (h : admit C skew judge now s a = some s')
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
  generalize hg : group C skew (s.chain a.gid) = g at hp hq
  have nd : (g.proposals.map Proposal.id).Nodup := hg ▸ hi.ids_nodup a.gid
  have fresh : p.id ≠ idOf C a := by
    intro e
    obtain ⟨b, hb, eb⟩ := hi.ids a.gid p (hg ▸ hp)
    have ab : a = b := chain_digest_inj C a b (e.symm.trans eb)
    have twice := hi'.chain_line a.gid
    rw [chain] at twice
    have := (Line.props (chain_digest_inj C) twice).1
    exact (List.nodup_append.mp this).2.2 b hb a (by simp) ab.symm
  rw [step_group] at hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  have due : q'.due = some d := by
    have later := judge_later
      (direct (idOf C a) (g.ready skew a) a) a.time
    obtain ⟨q'', hq'', kept⟩ := later.proposals q' hq'
    have id'' : q''.id = p.id := kept.id.symm.trans same
    rcases direct_old hq'' with new | ⟨p₁, hp₁, e₁, u₁⟩
    · exact absurd (id''.symm.trans new) fresh
    obtain ⟨p₀, hp₀, k₀, keeps₀⟩ := (aged_ready skew g a).proposals p₁ hp₁
    have : p₀ = p := eq_of_id nd hp₀ hp (k₀.id.symm.trans (e₁.trans id''))
    rw [kept.due, ← u₁]
    exact keeps₀ d (this ▸ had)
  change (if _ then some (q'.due.getD _) else Option.none).isSome at still
  show (if _ then some (q'.due.getD _) else Option.none) = some d
  split
  · rw [due]; rfl
  · rename_i no; rw [if_neg no] at still; cases still

end KelGroups.Sovereign
