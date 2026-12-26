/-
  KelGroups.Sovereign.Fly — a group leaves a server that does not help.

  Somebody gives another server a copy of the group. That server waits: it
  records only that the group comes to it, one admin at a time, and the group is
  there once more than half of all the admins, silent or not, have said so.
-/
import KelGroups.Sovereign.Answers

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

/-! ## Facts used below -/

theorem nodup_length_le {l m : List Ident} (nd : l.Nodup) (of : ∀ x ∈ l, x ∈ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    have hx : x ∈ m := of x (.head _)
    have rest : l.length ≤ (m.erase x).length := by
      refine ih nd.2 fun y hy => ?_
      have : y ≠ x := fun e => nd.1 (e ▸ hy)
      exact (List.mem_erase_of_ne this).mpr (of y (.tail _ hy))
    rw [List.length_erase_of_mem hx] at rest
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

theorem landed_no_place (g : Group) (t : Nat) (site : Site) :
    ∀ p ∈ (g.landed t site).proposals, p.mutation.isPlace = false := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa using (List.mem_filter.mp hq).2

/-- With no change of place open, enacting changes leaves the group where it
    is. -/
theorem enactFull_place (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening),
      (∀ p ∈ acc.1.proposals, p.mutation.isPlace = false) →
      (enactFull t n acc).1.place = acc.1.place := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro acc none
    unfold enactFull
    split
    · rfl
    · rename_i p hp
      have mem := List.mem_of_find?_eq_some hp
      have kind := none p mem
      have stays : (enact acc.1 t p).1.place = acc.1.place := by
        unfold enact
        dsimp only
        split
        · rw [lapse_place]
          cases hm : p.mutation <;> rw [hm] at kind <;> first
            | rfl
            | cases kind
        · rfl
      rw [ih _ fun q hq => ?_]
      · exact stays
      · obtain ⟨r, hr, kept⟩ := (later_enact (t := t) mem).proposals q hq
        rw [kept.mutation]
        exact none r hr

theorem judge_place (skew : Nat) (g : Group) (t : Nat)
    (none : ∀ p ∈ g.proposals, p.mutation.isPlace = false) :
    (judge skew g t).1.place = g.place :=
  enactFull_place t _ (cleanup g, []) fun q hq => by
    obtain ⟨r, hr, kept⟩ := (later_cleanup g).proposals q hq
    rw [kept.mutation]
    exact none r hr

/-- No recorded group holds a place said by more than half of its admins and is
    not there. -/
theorem never_half_said {skew : Nat} (chain : List Action) (site : Site) :
    (group C skew chain).moreThanHalf
      ((group C skew chain).saidBy (group C skew chain).coming site) = false := by
  have empty : ∀ g : Group, g.coming = [] →
      g.moreThanHalf (g.saidBy g.coming site) = false := by
    intro g e
    have nobody : g.admins.filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    simp [Group.moreThanHalf, Group.saidBy, e, nobody]
  suffices ∀ rev : List Action,
      (group C skew rev.reverse).moreThanHalf
        ((group C skew rev.reverse).saidBy
          (group C skew rev.reverse).coming site) = false by
    simpa using this chain.reverse
  intro rev
  induction rev with
  | nil => exact empty _ rfl
  | cons a rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = c at ih ⊢
    rw [group_append]
    by_cases come : a.payload.isCome = true
    · obtain ⟨to, key, ha⟩ := is_come come
      rw [step_come _ _ _ _ ha]
      rcases arrive_cases skew (group C skew c) a.time a.signer ⟨some to, key⟩
        with ⟨short, e⟩ | ⟨_, e⟩ <;> rw [e]
      · show (group C skew c).moreThanHalf ((group C skew c).saidBy
          ((group C skew c).coming ++ [(a.signer, ⟨some to, key⟩)]) site) = false
        by_cases here : site = ⟨some to, key⟩
        · rw [here]; exact short
        · have same : (group C skew c).saidBy
              ((group C skew c).coming ++ [(a.signer, ⟨some to, key⟩)]) site =
              (group C skew c).saidBy (group C skew c).coming site := by
            unfold Group.saidBy
            refine List.filter_congr fun x _ => ?_
            simp [here]
          rw [same]; exact ih
      · exact empty _ rfl
    · rw [step_group _ _ _ _ (by simpa using come)]
      exact empty _ rfl

/-- A server waits for a group at the address it was given the copy for. -/
theorem waits_since {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) :
    ∀ gid here, w.waits gid = some here → w.since gid = some here := by
  induction hw with
  | empty _ => intro _ _ h; cases h
  | @step w r _ ih =>
    intro gid here
    cases r with
    | host e => exact ih gid here
    | rotate r =>
      simp only [Server.step]; split
      · exact ih gid here
      · exact ih gid here
    | admit now a =>
      simp only [Server.step]; split
      · rw [(arrived_state C _ _ _).2.1]
        unfold Server.arrived
        split
        · split
          · intro h
            refine ih gid here ?_
            by_cases e : gid = a.gid
            · subst e; simp at h
            · simpa [upd_other _ _ e] using h
          · exact ih gid here
        · exact ih gid here
      · exact ih gid here
    | start now here' gid' copy =>
      simp only [Server.step]
      cases hs : w.start C skew judge now here' gid' copy with
      | none => exact ih gid here
      | some w' =>
        obtain ⟨_, _, _, _, since, _, waits⟩ := start_some C hs
        show w'.waits gid = some here → w'.since gid = some here
        rw [since, waits]
        by_cases e : gid = gid'
        · subst e
          simp only [upd_same]
          split
          · intro h; cases h
          · exact id
        · rw [upd_other _ _ e, upd_other _ _ e]
          exact ih gid here

/-! ## While it waits -/

/-- A server takes, of a group it waits for, only a coming that names its own
    address and key. -/
theorem takes_only_its_own {skew : Nat} {w : Server} {a : Action}
    {here : Address} (waits : w.waits a.gid = some here)
    (yes : w.takes C skew a = true) : a.payload = .come here w.key := by
  simpa [Server.takes, waits] using yes

/-- A server that is not waiting for a group takes no coming of it: where the
    group is served, the admins move it by their vote. -/
theorem a_served_group_takes_no_coming {skew : Nat} {w : Server} {a : Action}
    (served : w.waits a.gid = none) (coming : a.payload.isCome = true) :
    w.takes C skew a = false := by
  simp [Server.takes, served, coming]

/-- A server that waits for a group records nothing of it but that it comes to
    this address, with this server's key. -/
theorem waiting_records_only_comings {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) {gid : GroupId} {here : Address}
    (waits : w.waits gid = some here) (r : Request)
    (not_started : ∀ now at_ copy, r ≠ .start now at_ gid copy) :
    (w.step C skew judge r).state.chain gid = w.state.chain gid ∨
      ∃ a, (w.step C skew judge r).state.chain gid = w.state.chain gid ++ [a] ∧
        a.payload = .come here w.key := by
  cases r with
  | host e =>
    left
    simp only [Server.step, step]
    cases h : host C w.state e with
    | none => rfl
    | some s' => obtain ⟨_, rfl⟩ := host_some C h; rfl
  | rotate r =>
    left
    simp only [Server.step]
    split
    · simp only [step]
      cases h : rotate C w.state r with
      | none => rfl
      | some s' => obtain ⟨_, rfl⟩ := rotate_some C h; rfl
    · rfl
  | admit now a =>
    simp only [Server.step]
    split
    · rename_i takes
      rw [(arrived_state C _ _ _).1]
      simp only [step]
      cases h : admit C skew judge now w.state a with
      | none => exact .inl rfl
      | some s' =>
        obtain ⟨_, rfl⟩ := (admit_some C).mp h
        by_cases same : a.gid = gid
        · exact .inr ⟨a, by simp [State.append, same],
            takes_only_its_own C (same ▸ waits) takes⟩
        · exact .inl (by simp [State.append, upd_other _ _ (Ne.symm same)])
    · exact .inl rfl
  | start now here' gid' copy =>
    left
    have other : gid ≠ gid' := by
      intro e; exact not_started now here' copy (by rw [e])
    simp only [Server.step]
    cases hs : w.start C skew judge now here' gid' copy with
    | none => rfl
    | some w' =>
      have reach := lives_reachable C hw
      obtain ⟨_, copied, _⟩ := start_some C hs
      have hi : Inv C skew
          (if w.state.chain gid' = [] then w.state.without gid' else w.state) := by
        split
        · rename_i e
          exact inv_reachable C (without_reachable C reach e)
        · exact inv_reachable C reach
      obtain ⟨chain, _⟩ := perform_copy_only C other copy _ _ hi copied
      show w'.state.chain gid = w.state.chain gid
      rw [chain]
      split <;> rfl

/-- Of its members' own histories it records that, and their changes of key. -/
theorem waiting_members_only_come_or_change_key {skew : Nat} {judge : Judge}
    {w : Server} (hw : Lives C skew judge w) {gid : GroupId} {here : Address}
    (waits : w.waits gid = some here) (r : Request)
    (not_started : ∀ now at_ copy, r ≠ .start now at_ gid copy)
    {x : Ident} (mine : home (w.state.kel x) = some gid) :
    (w.step C skew judge r).state.kel x = w.state.kel x ∨
      (∃ a, a.payload = .come here w.key ∧
        (w.step C skew judge r).state.kel x = w.state.kel x ++ [.ixn a]) ∨
      (∃ rot, (w.step C skew judge r).state.kel x = w.state.kel x ++ [.rot rot]) := by
  have reach := lives_reachable C hw
  cases r with
  | host e =>
    left
    simp only [Server.step, step]
    cases h : host C w.state e with
    | none => rfl
    | some s' =>
      obtain ⟨he, rfl⟩ := host_some C h
      have : x ≠ e.pfx := by intro e'; rw [e', he] at mine; cases mine
      simp [upd_other _ _ this]
  | rotate r =>
    simp only [Server.step]
    split
    · simp only [step]
      cases h : rotate C w.state r with
      | none => exact .inl rfl
      | some s' =>
        obtain ⟨_, rfl⟩ := rotate_some C h
        by_cases e : x = r.pfx
        · subst e
          exact .inr (.inr ⟨r, by simp⟩)
        · exact .inl (by simp [upd_other _ _ e])
    · exact .inl rfl
  | admit now a =>
    simp only [Server.step]
    split
    · rename_i takes
      rw [(arrived_state C _ _ _).1]
      simp only [step]
      cases h : admit C skew judge now w.state a with
      | none => exact .inl rfl
      | some s' =>
        obtain ⟨adm, rfl⟩ := (admit_some C).mp h
        by_cases e : x = a.signer
        · subst e
          have home_ := signer_home C (inv_reachable C reach) adm
          have same : a.gid = gid := Option.some.inj (home_.symm.trans mine)
          exact .inr (.inl ⟨a, takes_only_its_own C (same ▸ waits) takes,
            by simp [State.append]⟩)
        · exact .inl (by simp [State.append, upd_other _ _ e])
    · exact .inl rfl
  | start now here' gid' copy =>
    left
    have other : gid ≠ gid' := by
      intro e; exact not_started now here' copy (by rw [e])
    simp only [Server.step]
    cases hs : w.start C skew judge now here' gid' copy with
    | none => rfl
    | some w' =>
      obtain ⟨_, copied, _⟩ := start_some C hs
      have hi : Inv C skew
          (if w.state.chain gid' = [] then w.state.without gid' else w.state) := by
        split
        · rename_i e
          exact inv_reachable C (without_reachable C reach e)
        · exact inv_reachable C reach
      obtain ⟨_, kel⟩ := perform_copy_only C other copy _ _ hi copied
      have kept : (if w.state.chain gid' = [] then w.state.without gid'
          else w.state).kel x = w.state.kel x := by
        split
        · refine without_kel ?_
          rw [mine]
          exact fun e => other (Option.some.inj e)
        · rfl
      show w'.state.kel x = w.state.kel x
      rw [kel x (by rw [kept]; exact mine), kept]

/-- Saying that the group comes changes nothing else: not who is a member or
    an admin, not who is present, no setting, no open question, not where the
    group is. -/
theorem a_coming_short_of_half_changes_nothing {skew : Nat} (g : Group)
    (t : Nat) (x : Ident)
    (site : Site)
    (short : g.moreThanHalf (g.saidBy (g.coming ++ [(x, site)]) site) = false) :
    g.arrive skew t x site =
      { g with coming := g.coming ++ [(x, site)], last := t } := by
  have short' : g.brings x site = false := short
  simp [Group.arrive, short']

/-! ## More than half of all the admins -/

/-- The group is there exactly when more than half of all the admins have said
    so: with fewer it stays where it was. -/
theorem there_exactly_from_more_than_half {skew : Nat} (idOf : Action → Digest)
    (g : Group) (a : Action) (to : Address) (key : ServerKey)
    (coming : a.payload = .come to key) (elsewhere : g.place ≠ ⟨some to, key⟩) :
    (g.step idOf skew a).group.place = ⟨some to, key⟩ ↔
      g.admins.length <
        2 * (g.saidBy (g.coming ++ [(a.signer, ⟨some to, key⟩)])
          ⟨some to, key⟩).length := by
  rw [step_come idOf skew g a coming]
  have brings : g.brings a.signer ⟨some to, key⟩ = true ↔
      g.admins.length < 2 * (g.saidBy (g.coming ++ [(a.signer, ⟨some to, key⟩)])
        ⟨some to, key⟩).length := by
    simp [Group.brings, Group.moreThanHalf]
  rw [← brings]
  rcases arrive_cases skew g a.time a.signer ⟨some to, key⟩
    with ⟨short, e⟩ | ⟨brought, e⟩ <;> rw [e]
  · rw [short]
    exact ⟨fun h => absurd h elsewhere, fun h => by cases h⟩
  · exact ⟨fun _ => brought, fun _ => judge_place skew _ _ (landed_no_place g _ _)⟩

/-- A server that waits for a group has not heard it from more than half of
    the admins, and does not serve it. -/
theorem waiting_is_short_of_half {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) {gid : GroupId} {here : Address}
    (waits : w.waits gid = some here) :
    let g := group C skew (w.state.chain gid)
    g.moreThanHalf (g.saidBy g.coming ⟨some here, w.key⟩) = false ∧
      w.serves C skew gid = false := by
  refine ⟨never_half_said C (skew := skew) _ _, ?_⟩
  simp [Server.serves, waits]

/-- The coming that makes more than half of them makes the server serve it. -/
theorem served_from_more_than_half {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) {gid : GroupId} {here : Address}
    (waits : w.waits gid = some here) {now : Nat} {a : Action}
    (same : a.gid = gid) (yes : w.records C skew judge now a = true)
    (enough :
      let g := group C skew (w.state.chain gid)
      g.moreThanHalf
        (g.saidBy (g.coming ++ [(a.signer, ⟨some here, w.key⟩)])
          ⟨some here, w.key⟩) = true) :
    (w.step C skew judge (.admit now a)).serves C skew gid = true := by
  simp only [Server.records, Bool.and_eq_true] at yes
  obtain ⟨takes, ok⟩ := yes
  obtain ⟨s', ht⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨_, rfl⟩ := (admit_some C).mp ht
  have come := takes_only_its_own C (same ▸ waits) takes
  have after : (step C skew judge w.state (.admit now a)).chain gid =
      w.state.chain gid ++ [a] := by
    simp [step, ht, State.append, same]
  have there : (group C skew (w.state.chain gid ++ [a])).place =
      ⟨some here, w.key⟩ := by
    rw [group_append, step_come _ _ _ _ come]
    rcases arrive_cases skew (group C skew (w.state.chain gid)) a.time a.signer
      ⟨some here, w.key⟩ with ⟨short, _⟩ | ⟨_, e⟩
    · have : (group C skew (w.state.chain gid)).brings a.signer
          ⟨some here, w.key⟩ = true := enough
      rw [short] at this; cases this
    · rw [e]
      exact judge_place skew _ _ (landed_no_place _ _ _)
  have since : w.since gid = some here := waits_since C hw gid here waits
  simp only [Server.step, takes, if_true]
  rw [same]
  unfold Server.arrived
  simp only [waits, after, there, beq_self_eq_true, if_true]
  simp [Server.serves, place, after, there, since]

/-- With two admins both have to say it: one cannot take the group from the
    other. With one, that one is more than half. -/
theorem two_admins_both (g : Group) (two : g.admins.length = 2)
    (said : List (Ident × Site)) (site : Site) (nd : g.admins.Nodup)
    (there : g.moreThanHalf (g.saidBy said site) = true) :
    ∀ x ∈ g.admins, (x, site) ∈ said := by
  intro x hx
  have sub : (g.saidBy said site).Sublist g.admins := List.filter_sublist
  have all : g.saidBy said site = g.admins := by
    refine sub.eq_of_length_le ?_
    simp only [Group.moreThanHalf, decide_eq_true_eq] at there
    omega
  rw [← all] at hx
  simpa using (List.mem_filter.mp hx).2

/-! ## No copy is served on one person's word -/

/-- A copy given to a server is served at once only where the group's own
    history already puts it: at this address, with this server's key. Anywhere
    else the server waits. -/
theorem a_copy_alone_is_not_served {skew : Nat} {judge : Judge} {w w' : Server}
    {now : Nat} {here : Address} {gid : GroupId} {copy : List Op}
    (h : w.start C skew judge now here gid copy = some w') :
    w'.serves C skew gid = true ↔
      (group C skew (w'.state.chain gid)).place = ⟨some here, w.key⟩ := by
  obtain ⟨_, _, _, _, since, _, waits⟩ := start_some C h
  simp only [Server.serves, since, waits, upd_same, place, Bool.and_eq_true,
    beq_iff_eq]
  by_cases there : (group C skew (w'.state.chain gid)).place = ⟨some here, w.key⟩
  · simp [there]
  · simp [there]

/-! ## The arrival -/

/-- In a recorded group, no open proposal is approved by a majority of all the
    admins: it would have taken effect. -/
theorem nothing_stays_approved_by_all {skew : Nat} (chain : List Action) :
    ∀ p ∈ (group C skew chain).proposals,
      passesFull (group C skew chain) p = false := by
  suffices ∀ rev : List Action, ∀ p ∈ (group C skew rev.reverse).proposals,
      passesFull (group C skew rev.reverse) p = false by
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
      · exact judge_settles skew _ a.time
    · rw [step_group _ _ _ _ (by simpa using come)]
      exact judge_settles skew _ a.time

/-- Those kept by a narrower test are among those kept by a wider one. -/
theorem filter_sublist_filter {α : Type} {p q : α → Bool} (l : List α)
    (wider : ∀ x, p x = true → q x = true) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases kept : p a = true
    · rw [if_pos kept, if_pos (wider a kept)]; exact ih.cons₂ a
    · rw [if_neg kept]
      split
      · exact ih.cons a
      · exact ih

/-- Counting everybody as heard approves nothing more: an approval is only ever
    held from somebody present. -/
theorem landed_approves_nothing {g : Group} (s : Sound g) (t : Nat) (site : Site)
    (none : ∀ p ∈ g.proposals, passesFull g p = false) :
    ∀ q ∈ (cleanup (g.landed t site)).proposals,
      passesFull (cleanup (g.landed t site)) q = false := by
  intro q hq
  obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp').1
  have mem : p ∈ g.proposals := (List.mem_filter.mp hp).1
  refine Bool.eq_false_iff.mpr fun passes => ?_
  refine Bool.eq_false_iff.mp (none p mem) ?_
  have say : ∃ f : Ident → Bool, ∀ B,
      g.withSay p.mutation B = B.filter f := by
    have all : ∀ B : List Ident, B = B.filter fun _ => true := fun B =>
      (List.filter_eq_self.mpr fun _ _ => rfl).symm
    unfold Group.withSay
    by_cases three : 3 ≤ g.admins.length
    · cases p.mutation <;> first
        | exact ⟨fun _ => true, all⟩
        | exact ⟨_, fun _ => if_pos three⟩
    · cases p.mutation <;> first
        | exact ⟨fun _ => true, all⟩
        | exact ⟨fun _ => true, fun B => (if_neg three).trans (all B)⟩
  obtain ⟨f, hf⟩ := say
  have say' : ∀ B, (cleanup (g.landed t site)).withSay p.mutation B =
      B.filter f := fun B => by
    rw [← hf]; rfl
  simp only [passesFull, Bool.and_eq_true, decide_eq_true_eq] at passes ⊢
  obtain ⟨⟨elect, some⟩, enough⟩ := passes
  rw [say'] at some enough
  rw [say'] at enough
  refine ⟨⟨elect, by rw [hf]; exact some⟩, ?_⟩
  rw [hf, hf]
  refine Nat.le_trans enough ?_
  unfold counted Group.presentAdmins
  refine List.Sublist.length_le ?_
  rw [List.filter_filter, List.filter_filter, List.filter_filter,
    List.filter_filter]
  refine filter_sublist_filter _ fun x hx => ?_
  simp only [Bool.and_eq_true] at hx ⊢
  obtain ⟨⟨⟨approved, own⟩, say_⟩, _⟩ := hx
  have was : x ∈ p.approvals := by
    have := List.contains_iff_mem.mp approved
    exact List.contains_iff_mem.mp (List.mem_filter.mp this).2 |> fun _ =>
      (List.mem_filter.mp this).1
  exact ⟨⟨⟨List.contains_iff_mem.mpr was, own⟩, say_⟩, s.approvals_here p mem x was⟩

/-- The arrival. Right after it the group is where the admins said; members,
    admins and rules are what they were; every member counts as heard at that
    time, so nobody is silent; no wait ends before the arrival plus the wait,
    indeed no open question has a deadline; and none of them is about the
    place. -/
theorem on_arrival {skew : Nat} {judge : Judge} {now : Nat} {s : State} {a : Action}
    (reach : Reachable C skew judge s) (ok : Admissible C skew judge now s a)
    (arrives : (group C skew (s.chain a.gid)).arrivesWith a = true) :
    let g := group C skew (s.chain a.gid)
    let g' := group C skew (s.chain a.gid ++ [a])
    (∃ to key, a.payload = .come to key ∧ g'.place = ⟨some to, key⟩) ∧
    g'.members = g.members ∧ g'.admins = g.admins ∧ g'.config = g.config ∧
    (∀ x ∈ g'.members, g'.here x = true ∧ g'.seen x = a.time) ∧
    (∀ p ∈ g'.proposals, ∀ d, p.due = some d → a.time + g'.config.wait ≤ d) ∧
    (∀ p ∈ g'.proposals, p.mutation.isPlace = false) ∧
    (∀ p ∈ g'.proposals, p.due = none) := by
  intro g g'
  have sound : Sound g := (inv_reachable C reach).sound a.gid
  unfold Group.arrivesWith at arrives
  split at arrives
  case h_2 => cases arrives
  rename_i to key come
  have after : g' = { (Sovereign.judge skew (g.landed a.time ⟨some to, key⟩) a.time).1 with
      last := a.time, coming := [] } := by
    show group C skew (s.chain a.gid ++ [a]) = _
    rw [group_append, step_come _ _ _ _ come]
    rcases arrive_cases skew g a.time a.signer ⟨some to, key⟩
      with ⟨short, _⟩ | ⟨_, e⟩
    · rw [short] at arrives; cases arrives
    · exact e
  have full := landed_approves_nothing sound a.time ⟨some to, key⟩
    (nothing_stays_approved_by_all C _)
  have judged : (Sovereign.judge skew (g.landed a.time ⟨some to, key⟩) a.time).1 =
      { cleanup (g.landed a.time ⟨some to, key⟩) with
        proposals := (cleanup (g.landed a.time ⟨some to, key⟩)).proposals.map
          (mark skew (cleanup (g.landed a.time ⟨some to, key⟩)) a.time) } := by
    unfold Sovereign.judge
    rw [enactFull_none
      (acc := (cleanup (g.landed a.time ⟨some to, key⟩), [])) full]
  rw [judged] at after
  -- with everybody heard, those present are all the admins
  have all : (cleanup (g.landed a.time ⟨some to, key⟩)).presentAdmins =
      (cleanup (g.landed a.time ⟨some to, key⟩)).admins := by
    refine List.filter_eq_self.mpr fun x hx => ?_
    have member : g.members.contains x = true :=
      List.contains_iff_mem.mpr (sound.admins_members x hx)
    show (g.here x || g.members.contains x) = true
    rw [member, Bool.or_true]
  have somebody : g.admins.isEmpty = false := by
    have enough : g.admins.length < 2 * (g.saidBy
        (g.coming ++ [(a.signer, ⟨some to, key⟩)]) ⟨some to, key⟩).length :=
      of_decide_eq_true arrives
    cases e : g.admins with
    | nil =>
      rw [Group.saidBy, e] at enough
      simp at enough
    | cons _ _ => rfl
  have nodue : ∀ p ∈ g'.proposals, p.due = Option.none := by
    intro p hp
    rw [after] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have nobody : passesPresent (cleanup (g.landed a.time ⟨some to, key⟩)) q =
        false := by
      unfold passesPresent
      rw [all]
      split
      · have : (cleanup (g.landed a.time ⟨some to, key⟩)).admins.isEmpty =
            false := somebody
        rw [this, Bool.false_and]
      · rename_i elect
        have no := full q hq
        unfold passesFull at no
        rw [all] at no
        simp only [Bool.not_eq_true] at elect
        simp only [elect, Bool.not_false, Bool.true_and] at no
        exact no
    show (if _ then _ else _) = _
    rw [nobody]
    rfl
  refine ⟨⟨to, key, come, by rw [after]; rfl⟩, by rw [after]; rfl,
    by rw [after]; rfl, by rw [after]; rfl, fun x hx => ?_,
    fun p hp d hd => ?_, fun p hp => ?_, nodue⟩
  · have member : g.members.contains x = true := by
      rw [after] at hx
      exact List.contains_iff_mem.mpr hx
    rw [after]
    refine ⟨?_, ?_⟩
    · show (g.here x || g.members.contains x) = true
      rw [member, Bool.or_true]
    · show (if g.members.contains x then a.time else g.seen x) = a.time
      rw [if_pos member]
  · rw [nodue p hp] at hd
    cases hd
  · rw [after] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    have kept : (!o.mutation.isPlace) = true := (List.mem_filter.mp ho).2
    show o.mutation.isPlace = false
    simpa using kept

/-! ## Two places -/

/-- Two sets, each more than half of the same admins, have one in common. -/
theorem two_halves_share (g : Group) (first second : List Ident)
    (nd₁ : first.Nodup) (nd₂ : second.Nodup)
    (of₁ : ∀ x ∈ first, x ∈ g.admins) (of₂ : ∀ x ∈ second, x ∈ g.admins)
    (h₁ : g.moreThanHalf first = true) (h₂ : g.moreThanHalf second = true) :
    ∃ x, x ∈ first ∧ x ∈ second := by
  refine Classical.byContradiction fun none => ?_
  have nd : (first ++ second).Nodup :=
    List.nodup_append.mpr ⟨nd₁, nd₂, fun x hx y hy e => none ⟨x, hx, e ▸ hy⟩⟩
  have len : (first ++ second).length ≤ g.admins.length := by
    refine nodup_length_le nd fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact of₁ x hx
    · exact of₂ x hx
  simp only [Group.moreThanHalf, decide_eq_true_eq] at h₁ h₂
  rw [List.length_append] at len
  omega

/-- A coming and a change that passed at once, on the approvals of a majority
    of all the admins, share an admin. -/
theorem a_coming_and_a_change_passed_at_once_share {g : Group} {p : Proposal}
    (s : Sound g) (move : p.mutation.isPlace = true)
    (passed : passesFull g p = true) (who : List Ident) (nd : who.Nodup)
    (of : ∀ x ∈ who, x ∈ g.admins) (more : g.moreThanHalf who = true) :
    ∃ x ∈ who, x ∈ p.approvals := by
  obtain ⟨_, _, V, m⟩ := passesFull_needs s passed
  have all : g.withSay p.mutation g.admins = g.admins := by
    cases hm : p.mutation <;> rw [hm] at move <;> first | rfl | cases move
  rw [all] at m
  have half : g.moreThanHalf (V ++ []) = true ∨ g.admins.length ≤ 2 * V.length :=
    .inr (Nat.le_trans (le_twice_majority _) (Nat.mul_le_mul_left 2 m.enough))
  have here : ∀ x ∈ V, x ∈ g.admins := fun x hx => by
    have := (withSay_sublist g p.mutation g.presentAdmins).subset (m.voters x hx)
    exact (List.mem_filter.mp this).1
  refine Classical.byContradiction fun none => ?_
  have nd' : (who ++ V).Nodup :=
    List.nodup_append.mpr ⟨nd, m.distinct, fun x hx y hy e =>
      none ⟨x, hx, m.approved x (e ▸ hy)⟩⟩
  have len : (who ++ V).length ≤ g.admins.length := by
    refine nodup_length_le nd' fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact of x hx
    · exact here x hx
  have := Nat.le_trans (le_twice_majority g.admins.length)
    (Nat.mul_le_mul_left 2 m.enough)
  simp only [Group.moreThanHalf, decide_eq_true_eq] at more
  rw [List.length_append] at len
  omega

/-- The same admin, from the same history of their own, says two things that
    follow the same event: the proof against them. -/
theorem two_places_two_actions_after_one {skew : Nat} {judge : Judge}
    {s s' : State} {now now' : Nat} {a a' : Action}
    (same_kel : s.kel a.signer = s'.kel a.signer) (signer : a'.signer = a.signer)
    (ok : Admissible C skew judge now s a)
    (ok' : Admissible C skew judge now' s' a')
    (differ : a.payload ≠ a'.payload) :
    a ≠ a' ∧ a.p = a'.p := by
  refine ⟨fun e => differ (by rw [e]), ?_⟩
  have first := ok.2.1
  have second := ok'.2.1
  rw [signer, ← same_kel] at second
  exact Option.some.inj (first.symm.trans second)

/-! ## Judging which server is the group's -/

/-- Two who have the same history put the group in the same place, whichever
    servers they got it from; and the answers of a server with another key do
    not count for it, however long its history. -/
theorem the_history_says_where {skew : Nat} {judge : Judge} {w w' : Server}
    (hw : Lives C skew judge w) (hw' : Lives C skew judge w') {gid : GroupId}
    (same : head C (w.state.chain gid) = head C (w'.state.chain gid))
    (x : Said)
    (other : x.key ≠ (group C skew (w.state.chain gid)).place.key) :
    (group C skew (w.state.chain gid)).place =
        (group C skew (w'.state.chain gid)).place ∧
      x.counts C skew (w'.state.chain gid) = false := by
  have equal : w.state.chain gid = w'.state.chain gid :=
    chain_of_head C ((inv_reachable C (lives_reachable C hw)).chain_line gid)
      ((inv_reachable C (lives_reachable C hw')).chain_line gid) same
  rw [← equal]
  exact ⟨rfl, by simpa [Said.counts] using Ne.symm other⟩

end KelGroups.Sovereign
