/-
  KelGroups.Sovereign.Theorems — the guarantees of admission, group chain and
  core membership (T0–T6), for every choice of the assumptions structure, the
  clock skew and the application's judge.

  An action now runs the group forward to its time before it has its effect,
  and votes can take effect with it. Where that made a guarantee of the
  previous model false, its docstring says what no longer holds and why, and
  the statement is what does hold.
-/
import KelGroups.Sovereign.NeverStalls

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions) {skew : Nat} {judge : Judge} {now : Nat}

/-! ## T0 — admission is exactly the admission conditions -/

/-- T0: an action is admitted iff the signature is valid, `p` is the signer's
    KEL tip, `prev` is the group head, a genesis opens an absent group whose
    id is its signer's identifier, made to found it, and the group rules hold at
    the server's clock; the admitted state is the old one with the action
    appended. -/
theorem admit_iff (s s' : State) (a : Action) :
    admit C skew judge now s a = some s' ↔
      (C.sigOk a = true ∧
       tip C (s.kel a.signer) = some a.p ∧
       head C (s.chain a.gid) = a.prev ∧
       (a.payload.isGenesis = true → 
         s.chain a.gid = [] ∧ a.gid = a.signer ∧ home (s.kel a.signer) = some a.gid) ∧
       groupOk skew (madeFor s a.gid) judge now (s.chain a.gid)
         (group C skew (s.chain a.gid)) a = true) ∧
      s' = s.append a :=
  admit_some C

/-! ## T1 — atomic admission -/

/-- T1: admission either refuses and the step leaves the state unchanged, or
    extends the signer's KEL by exactly the action and its group's chain by
    exactly the action, moving that group's head to the action's digest and
    leaving every other KEL and every other group untouched. -/
theorem admit_atomic (s : State) (a : Action) :
    (admit C skew judge now s a = none ∧
      step C skew judge s (.admit now a) = s) ∨
    ∃ s', admit C skew judge now s a = some s' ∧
      step C skew judge s (.admit now a) = s' ∧
      s'.kel a.signer = s.kel a.signer ++ [.ixn a] ∧
      (∀ i, i ≠ a.signer → s'.kel i = s.kel i) ∧
      s'.chain a.gid = s.chain a.gid ++ [a] ∧
      head C (s'.chain a.gid) = some (C.digest (.ixn a)) ∧
      (∀ g, g ≠ a.gid → s'.chain g = s.chain g) := by
  cases h : admit C skew judge now s a with
  | none => exact .inl ⟨rfl, by simp [step, h]⟩
  | some s' =>
    obtain ⟨_, rfl⟩ := (admit_some C).mp h
    refine .inr ⟨_, rfl, by simp [step, h], by simp [State.append], fun i hi => ?_,
      by simp [State.append], by simp [State.append, head_append], fun g hg => ?_⟩
    · simp [State.append, upd_other _ _ hi]
    · simp [State.append, upd_other _ _ hg]

/-- Rotation extends only the rotating KEL and changes no group. -/
theorem rotate_effect (s s' : State) (r : Rotation) (h : rotate C s r = some s') :
    s'.kel r.pfx = s.kel r.pfx ++ [.rot r] ∧
    (∀ i, i ≠ r.pfx → s'.kel i = s.kel i) ∧
    s'.chain = s.chain := by
  obtain ⟨_, rfl⟩ := rotate_some C h
  exact ⟨by simp, fun i hi => by simp [upd_other _ _ hi], rfl⟩

/-! ## T2 — single-line chain -/

/-- T2 (step): an admitted action's `prev` is its group's head before admission. -/
theorem admitted_prev_is_head (s s' : State) (a : Action) (h : admit C skew judge now s a = some s') :
    head C (s.chain a.gid) = a.prev :=
  ((admit_some C).mp h).1.2.2.1

/-- T2 (reachable): every group's chain is a single `prev`-linked line from
    its genesis, all of whose actions carry that group's id. -/
theorem chain_is_line (s : State) (hs : Reachable C skew judge s) (g : GroupId) :
    ChainLine C (s.chain g) ∧ ∀ a ∈ s.chain g, a.gid = g :=
  let hi := inv_reachable C hs
  ⟨hi.chain_line g, hi.chain_gid g⟩

/-! ## T3 — at most once -/

/-- T3: an action in a group's chain on a reachable state is refused at that
    state and at every later state. -/
theorem replay_refused (s s' : State) (a : Action) (g : GroupId)
    (hs : Reachable C skew judge s) (ha : a ∈ s.chain g) (hss' : Steps C skew judge s s') :
    admit C skew judge now s' a = none := by
  have hi := inv_reachable C (steps_trans C hs hss')
  have ha' : a ∈ s'.chain g := ((steps_prefix C hss').2 g).subset ha
  have hg := hi.chain_gid g a ha'
  rw [admit_none]
  intro h'
  have hh := h'.2.2.1
  rw [hg] at hh
  cases hl : (s'.chain g).getLast? with
  | none => simp at hl; rw [hl] at ha'; simp at ha'
  | some z =>
    simp [head, hl] at hh
    exact (Line.props (chain_digest_inj C) (hi.chain_line g)).2.2 z hl a ha' hh.symm

/-- T3 (immediate, any state): an action just admitted is refused if resent. -/
theorem resend_refused (s s' : State) (a : Action) (h : admit C skew judge now s a = some s') :
    admit C skew judge now s' a = none := by
  obtain ⟨_, rfl⟩ := (admit_some C).mp h
  rw [admit_none]
  intro h'
  have hh := h'.2.2.1
  simp [State.append, head_append] at hh
  exact C.no_self_prev a hh.symm

/-! ## T4 — stale `p` -/

/-- T4: an action whose `p` is not its signer's current KEL tip is refused. -/
theorem stale_p_refused (s : State) (a : Action) (h : tip C (s.kel a.signer) ≠ some a.p) :
    admit C skew judge now s a = none := by
  rw [admit_none]
  exact fun h' => h h'.2.1

/-- T4: an action built against tip t is refused after an admitted rotation
    of its signer, in any group. -/
theorem stale_after_rotation (s s' : State) (r : Rotation) (a : Action) (t : Digest)
    (hr : rotate C s r = some s') (ht : tip C (s.kel r.pfx) = some t)
    (hsig : a.signer = r.pfx) (hp : a.p = t) :
    admit C skew judge now s' a = none := by
  obtain ⟨htr, rfl⟩ := rotate_some C hr
  rw [ht] at htr
  rw [admit_none]
  intro h'
  have htip := h'.2.1
  rw [hsig] at htip
  simp [tip_append] at htip
  apply C.no_self_p (.rot r)
  simp [Event.p]
  rw [htip, hp]; exact (Option.some.inj htr).symm

/-- T4: an action built against tip t is refused after any other admitted
    action of its signer, in any group. -/
theorem stale_after_action (s s' : State) (b a : Action) (t : Digest)
    (hb : admit C skew judge now s b = some s') (ht : tip C (s.kel b.signer) = some t)
    (hsig : a.signer = b.signer) (hp : a.p = t) :
    admit C skew judge now s' a = none := by
  obtain ⟨hb', rfl⟩ := (admit_some C).mp hb
  have htb := hb'.2.1
  rw [ht] at htb
  rw [admit_none]
  intro h'
  have htip := h'.2.1
  rw [hsig] at htip
  simp [State.append, tip_append] at htip
  apply C.no_self_p (.ixn b)
  simp [Event.p]
  rw [htip, hp]; exact (Option.some.inj htb).symm

/-- T4 (reachable): once the signer's KEL has grown past tip t, an action
    built against t is refused at every later state. -/
theorem stale_forever (s s' : State) (i : Ident) (a : Action) (t : Digest)
    (hs : Reachable C skew judge s) (ht : tip C (s.kel i) = some t) (hss' : Steps C skew judge s s')
    (hgrow : (s.kel i).length < (s'.kel i).length)
    (hsig : a.signer = i) (hp : a.p = t) :
    admit C skew judge now s' a = none := by
  have hi := inv_reachable C (steps_trans C hs hss')
  obtain ⟨u, hu⟩ := (steps_prefix C hss').1 i
  obtain ⟨e, he, hde⟩ := tip_some C ht
  rw [admit_none]
  intro h'
  have htip := h'.2.1
  rw [hsig, ← hu] at htip
  have hune : u ≠ [] := by
    rintro rfl; rw [← hu] at hgrow; simp at hgrow
  obtain ⟨e', he', hde'⟩ := tip_some C htip
  have hee : e' = e := C.digest_inj _ _ (by rw [hde', hp, hde])
  have hu' : e' ∈ u := by
    rw [List.getLast?_append] at he'
    cases hl : u.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hune
    | some y => rw [hl] at he'; simp at he'; subst he'; exact List.mem_of_getLast? hl
  have hnd := (Line.props C.digest_inj (hi.kel_line i)).1
  rw [← hu, List.nodup_append] at hnd
  exact hnd.2.2 e (List.mem_of_getLast? he) e' hu' hee.symm

/-! ## T5 — membership and admin authorisation -/

/-- T5: the signer of an admitted non-genesis action is a current member. -/
theorem admitted_signer_member (s s' : State) (a : Action)
    (h : admit C skew judge now s a = some s')
    (hg : a.payload.isGenesis = false) :
    a.signer ∈ (roster C skew (s.chain a.gid)).members := by
  have rules := (admissible_rules C ((admit_some C).mp h).1).2.2.2.1
  rw [hg] at rules
  exact judgedOn_members _ a _ (rules.resolve_left (by decide))

/-- T5: adding, and proposing anything but an election, take a signer who is
    an admin once what was due at the action's time has happened.

    Changed: removing, granting and revoking are no longer actions of one
    admin but proposals; and the signer may have become an admin just then, by
    an election that fell due, so the admins are those of the group run
    forward, not those recorded before. -/
theorem admitted_admin_signer (s s' : State) (a : Action)
    (h : admit C skew judge now s a = some s')
    (hk : (∃ x, a.payload = .add x) ∨
      ∃ m, a.payload = .propose m ∧ m.isElect = false) :
    a.signer ∈ (advance (group C skew (s.chain a.gid)) a.time).1.admins := by
  have rules := (admissible_rules C ((admit_some C).mp h).1).2.2.2.2.1
  rcases hk with ⟨x, hk⟩ | ⟨m, hk, hm⟩
  · simp only [Group.judgedOn, hk, Payload.isCome, Bool.false_eq_true, if_false,
      membershipOk, Bool.and_eq_true] at rules
    exact List.contains_iff_mem.mp rules.1.1
  · simp only [Group.judgedOn, hk, Payload.isCome, Bool.false_eq_true, if_false,
      membershipOk, hm, Bool.false_or, Bool.and_eq_true] at rules
    exact List.contains_iff_mem.mp rules.1.1

/-- T5: an admitted leave leaves its signer neither member nor admin.

    Changed: it is no longer true that a leave changes nobody else. Votes that
    fell due happen first, and judging the open proposals after the leave can
    enact one that had no majority while the signer counted. -/
theorem leave_removes_signer (s s' : State) (a : Action)
    (hs : Reachable C skew judge s)
    (h : admit C skew judge now s a = some s') (hl : a.payload = .leave) :
    a.signer ∉ (roster C skew (s'.chain a.gid)).members ∧
    a.signer ∉ (roster C skew (s'.chain a.gid)).admins := by
  obtain ⟨adm, rfl⟩ := (admit_some C).mp h
  have sound := (inv_admit C (inv_reachable C hs) adm).sound a.gid
  have chain : (s.append a).chain a.gid = s.chain a.gid ++ [a] := by
    simp [State.append]
  rw [chain] at sound ⊢
  have gone : a.signer ∉ (group C skew (s.chain a.gid ++ [a])).members := by
    intro hm
    rw [group_append, step_group _ _ _ _ (by simp [Payload.isCome, hl])] at hm
    have := judge_members skew _ a.time _ hm
    simp [direct, hl] at this
  exact ⟨gone, fun ha => gone (sound.admins_members _ ha)⟩

/-- T5: enacting a valid removal of x leaves x neither member nor admin.

    Changed: a removal is a vote, so there is no admitted remove action to
    speak of; what holds is what enacting one does. -/
theorem removed_not_member (g : Group) (t : Nat) (p : Proposal) (x : Ident)
    (hm : p.mutation = .remove x)
    (hv : (Mutation.remove x).validAt g = true) :
    x ∉ (enact g t p).1.members ∧ x ∉ (enact g t p).1.admins := by
  have valid : (Mutation.remove x).validAt
      { g with proposals := g.proposals.filter (·.id != p.id) } = true := hv
  unfold enact
  simp only [hm]
  rw [if_pos valid]
  unfold lapse
  dsimp only
  rw [(hush_keeps _ _ _).1, (hush_keeps _ _ _).2.1]
  simp [cleanup, Mutation.apply]

/-- T5: every action of a non-member in an existing group is refused. -/
theorem nonmember_refused (s : State) (a : Action)
    (hm : a.signer ∉ (roster C skew (s.chain a.gid)).members)
    (hne : s.chain a.gid ≠ []) : admit C skew judge now s a = none := by
  rw [admit_none]
  intro h
  rcases (admissible_rules C h).2.2.2.1 with hg | hm'
  · exact hne (admissible_genesis C h hg)
  · exact hm (judgedOn_members _ a _ hm')

/-- T5: membership of a group is gained only by an admitted add of that
    identifier into that group, or by its own genesis of the group. -/
theorem member_gained_only_by_add (s : State) (op : Op) (g : GroupId) (x : Ident)
    (hx : x ∉ (roster C skew (s.chain g)).members)
    (hx' : x ∈ (roster C skew ((step C skew judge s op).chain g)).members) :
    ∃ now a, op = .admit now a ∧ a.gid = g ∧
      (a.payload = .add x ∨
        ((∃ c k, a.payload = .genesis c k) ∧ a.signer = x)) := by
  cases op with
  | host e =>
    exfalso; apply hx
    cases h : host C s e with
    | none => simpa [step, h] using hx'
    | some s' => obtain ⟨_, rfl⟩ := host_some C h; simpa [step, h] using hx'
  | rotate r =>
    exfalso; apply hx
    cases h : rotate C s r with
    | none => simpa [step, h] using hx'
    | some s' => obtain ⟨_, rfl⟩ := rotate_some C h; simpa [step, h] using hx'
  | admit now a =>
    cases h : admit C skew judge now s a with
    | none => exfalso; simp [step, h] at hx'; exact hx hx'
    | some s' =>
      obtain ⟨_, rfl⟩ := (admit_some C).mp h
      simp only [step, h, Option.getD_some] at hx'
      by_cases hg : g = a.gid
      · subst hg
        have chain : (s.append a).chain a.gid = s.chain a.gid ++ [a] := by
          simp [State.append]
        rw [chain] at hx'
        unfold roster at hx'
        rw [group_append] at hx'
        refine ⟨now, a, rfl, rfl, ?_⟩
        rcases step_members (skew := skew) hx' with old | new | new
        · exact absurd old hx
        · exact .inl new
        · exact .inr new
      · simp only [State.append, upd_other _ _ hg] at hx'; exact absurd hx' hx

/-- T5: nobody is a member of two groups. -/
theorem one_group (s : State) (hs : Reachable C skew judge s) {g h : GroupId} {x : Ident}
    (hg : x ∈ (roster C skew (s.chain g)).members)
    (hh : x ∈ (roster C skew (s.chain h)).members) : g = h := by
  have hi := inv_reachable C hs
  exact Option.some.inj ((hi.homes g x hg).symm.trans (hi.homes h x hh))

/-- T5: whoever ever acted in a group acted in no other, so the histories of a
    group's people hold nothing of another group. -/
theorem acts_in_one_group (s : State) (hs : Reachable C skew judge s) {g h : GroupId}
    {a b : Action} (ha : a ∈ s.chain g) (hb : b ∈ s.chain h) (hab : a.signer = b.signer) :
    g = h := by
  have hi := inv_reachable C hs
  exact Option.some.inj ((hi.signers g a ha).symm.trans (hab ▸ hi.signers h b hb))

/-- T5: adding an identity made for another group, or to found another, is
    refused. -/
theorem made_for_another_refused (s : State) (a : Action) (x : Ident)
    (hp : a.payload = .add x) (hx : home (s.kel x) ≠ some a.gid) :
    admit C skew judge now s a = none := by
  rw [admit_none]
  intro h
  have hr := (admissible_rules C h).2.2.2.2.1
  simp only [membershipOk, hp, madeFor, Bool.and_eq_true, beq_iff_eq] at hr
  exact hx hr.2

/-- T5: a group is founded by the identity whose identifier it has. -/
theorem founder_is_the_group (s : State) (hs : Reachable C skew judge s) {g : GroupId}
    {a : Action} (ha : a ∈ s.chain g) (hg : a.payload.isGenesis = true) : a.signer = g :=
  (inv_reachable C hs).founder g a ha hg

/-- An identifier's history starts with its own valid inception. -/
def Begun (s : State) : Prop :=
  ∀ x e es, s.kel x = .icp e :: es → e.pfx = x ∧ C.icpOk e = true

theorem begun_append {s : State} (h : Begun C s) {x : Ident} {ev : Event}
    (hn : ∀ e, ev ≠ .icp e) {y : Ident} {e : Inception} {es : List Event}
    (hk : upd s.kel x (s.kel x ++ [ev]) y = .icp e :: es) : e.pfx = y ∧ C.icpOk e = true := by
  by_cases hy : y = x
  · subst hy
    rw [upd_same] at hk
    cases ho : s.kel y with
    | nil => rw [ho] at hk; exact absurd (List.cons.inj hk).1 (hn e)
    | cons o os =>
      rw [ho] at hk
      exact h y e os (by rw [ho, (List.cons.inj hk).1])
  · rw [upd_other _ _ hy] at hk; exact h y e es hk

theorem begun_reachable {s : State} (hs : Reachable C skew judge s) : Begun C s := by
  induction hs with
  | refl => intro x e es h; cases h
  | tail op _ ih =>
    rename_i t _
    cases op with
    | host e =>
      simp only [step, host]
      split
      · rename_i hok
        intro x e' es hk
        by_cases hx : x = e.pfx
        · subst hx
          simp only [Option.getD_some, upd_same] at hk
          cases (List.cons.inj hk).1
          exact ⟨rfl, (Bool.and_eq_true _ _ ▸ hok).2⟩
        · simp only [Option.getD_some, upd_other _ _ hx] at hk
          exact ih x e' es hk
      · exact ih
    | rotate r =>
      simp only [step, rotate]
      split
      · intro x e es hk
        exact begun_append C ih (by intro e h; cases h) hk
      · exact ih
    | admit now a =>
      simp only [step, admit]
      split
      · intro x e es hk
        exact begun_append C ih (by intro e h; cases h) hk
      · exact ih

theorem home_of {s : State} (h : Begun C s) {x : Ident} {g : GroupId}
    (hx : home (s.kel x) = some g) : ∃ e, e.pfx = x ∧ C.icpOk e = true ∧ e.home = g := by
  cases hk : s.kel x with
  | nil => rw [hk] at hx; cases hx
  | cons ev es =>
    cases ev with
    | icp e => rw [hk] at hx; exact ⟨e, (h x e es hk).1, (h x e es hk).2, Option.some.inj hx⟩
    | _ => rw [hk] at hx; cases hx

/-- T5: nor does it act in two groups on two servers, whoever runs them and
    whatever application they serve: an identifier is for the same group
    everywhere. -/
theorem acts_in_one_group_everywhere {skew' : Nat} {judge' : Judge} (s t : State)
    (hs : Reachable C skew judge s) (ht : Reachable C skew' judge' t) {g h : GroupId}
    {a b : Action} (ha : a ∈ s.chain g) (hb : b ∈ t.chain h) (hab : a.signer = b.signer) :
    g = h := by
  obtain ⟨e, he, ok, rfl⟩ :=
    home_of C (begun_reachable C hs) ((inv_reachable C hs).signers g a ha)
  obtain ⟨e', he', ok', rfl⟩ :=
    home_of C (begun_reachable C ht) ((inv_reachable C ht).signers h b hb)
  rw [C.icp_unique e e' ok ok' (by rw [he, he', hab])]

/-- T5: whoever founded a group was made to found, and named no group. -/
theorem founder_named_no_group (s : State) (hs : Reachable C skew judge s) {g : GroupId}
    {a : Action} (ha : a ∈ s.chain g) (hg : a.payload.isGenesis = true) :
    ∃ e es, s.kel g = .icp e :: es ∧ e.group = none := by
  have hi := inv_reachable C hs
  have who := hi.founder g a ha hg
  have hh := hi.signers g a ha
  rw [who] at hh
  cases hk : s.kel g with
  | nil => rw [hk] at hh; cases hh
  | cons ev es =>
    cases ev with
    | icp e =>
      obtain ⟨hp, ok⟩ := begun_reachable C hs g e es hk
      refine ⟨e, es, rfl, ?_⟩
      cases hn : e.group with
      | none => rfl
      | some n =>
        rw [hk] at hh
        simp only [home, Inception.home, hn, Option.getD_some, Option.some.injEq] at hh
        exact absurd (hn.trans (by rw [hh, hp])) (C.icp_no_self e ok)
    | _ => rw [hk] at hh; cases hh

/-! ## T6 — last-admin guard -/

/-- T6: on every reachable state no group has members and no admin, and
    every admin is a member. -/
theorem admin_guard (s : State) (hs : Reachable C skew judge s) (g : GroupId) :
    ((roster C skew (s.chain g)).members ≠ [] →
      (roster C skew (s.chain g)).admins ≠ []) ∧
    ∀ y ∈ (roster C skew (s.chain g)).admins,
      y ∈ (roster C skew (s.chain g)).members :=
  let sound := (inv_reachable C hs).sound g
  ⟨sound.guard, sound.admins_members⟩

end KelGroups.Sovereign
