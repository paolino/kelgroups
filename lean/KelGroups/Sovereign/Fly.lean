/-
  KelGroups.Sovereign.Fly — a group leaves a server that does not help.

  Somebody gives another server a copy of the group. That server waits: it
  records only that the group comes to it, one admin at a time, and the group is
  there once more than half of all the admins, silent or not, have said so.

  The admins counted are those of the history the server was given, at the times
  written in it. Nobody vouches for those times once the server that recorded
  them is not asked: an admin who signs more at home, with old times, changes who
  the admins of their copy are. What stays is that nobody else's signature can be
  made, and that what a member holds is not taken from them: their longer
  history parts from the other.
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
        obtain ⟨_, _, _, _, since, _, waits, _⟩ := start_some C hs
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
    | regain now gid' copy =>
      simp only [Server.step]
      cases hs : w.regain C skew judge now gid' copy with
      | none => exact ih gid here
      | some w' =>
        rw [Option.getD_some, (regain_some C hs).2.2.2.2]
        exact ih gid here
    | startOver now here' gid' copy =>
      simp only [Server.step]
      cases hs : w.startOver C skew judge now here' gid' copy with
      | none => exact ih gid here
      | some w' =>
        obtain ⟨_, _, _, _, since, _, waits, _⟩ := startOver_some C hs
        show w'.waits gid = some here → w'.since gid = some here
        rw [since, waits]
        by_cases e : gid = gid'
        · subst e; simp only [upd_same]; exact id
        · rw [upd_other _ _ e, upd_other _ _ e]; exact ih gid here

/-! ## While it waits -/

/-- A server does not serve a group it waits for. -/
theorem waiting_not_served {skew : Nat} {w : Server} {gid : GroupId}
    {here : Address} (waits : w.waits gid = some here) :
    w.serves C skew gid = false := by
  simp [Server.serves, waits]

/-- Giving one group its lost actions back leaves every group that is not served
    as it was. -/
theorem regain_other {skew : Nat} {judge : Judge} {w w' : Server}
    (hw : Lives C skew judge w) {now : Nat} {gid other : GroupId}
    {copy : List Op} (hs : w.regain C skew judge now other copy = some w')
    (away : w.serves C skew gid = false) :
    gid ≠ other ∧ w'.state.chain gid = w.state.chain gid ∧
      (∀ x, home (w.state.kel x) = some gid → w'.state.kel x = w.state.kel x) ∧
      w' = { w with state := w'.state } := by
  obtain ⟨served, _, ht, _, shape⟩ := regain_some C hs
  have ne : gid ≠ other := by
    rintro rfl; rw [away] at served; cases served
  have keep := perform_copy_only C ne _ _ _
    (inv_reachable C (lives_reachable C hw)) ht
  exact ⟨ne, keep.1, keep.2, shape⟩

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
    this address, with this server's key: nothing but comings, or a longer copy
    given to it before anybody has signed
    (`a_longer_copy_ends_as_a_first_start`, `no_copy_once_signed`). -/
theorem waiting_records_only_comings {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) {gid : GroupId} {here : Address}
    (waits : w.waits gid = some here) (r : Request)
    (not_started : ∀ now at_ copy, r ≠ .start now at_ gid copy)
    (not_over : ∀ now at_ copy, r ≠ .startOver now at_ gid copy) :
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
  | regain now other copy =>
    left
    simp only [Server.step]
    cases hs : w.regain C skew judge now other copy with
    | none => rfl
    | some w' => exact (regain_other C hw hs (waiting_not_served C waits)).2.1
  | startOver now at_ other copy =>
    left
    have ne : gid ≠ other := by rintro rfl; exact not_over now at_ copy rfl
    simp only [Server.step]
    cases hs : w.startOver C skew judge now at_ other copy with
    | none => rfl
    | some w' => exact (startOver_other C (lives_reachable C hw) ne hs).1

/-- Of its members' own histories it records that, and their changes of key:
    nothing but comings and key changes, or a longer copy given to it before
    anybody has signed. -/
theorem waiting_members_only_come_or_change_key {skew : Nat} {judge : Judge}
    {w : Server} (hw : Lives C skew judge w) {gid : GroupId} {here : Address}
    (waits : w.waits gid = some here) (r : Request)
    (not_started : ∀ now at_ copy, r ≠ .start now at_ gid copy)
    (not_over : ∀ now at_ copy, r ≠ .startOver now at_ gid copy)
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
  | regain now other copy =>
    left
    simp only [Server.step]
    cases hs : w.regain C skew judge now other copy with
    | none => rfl
    | some w' =>
      exact (regain_other C hw hs (waiting_not_served C waits)).2.2.1 x mine
  | startOver now at_ other copy =>
    left
    have ne : gid ≠ other := by rintro rfl; exact not_over now at_ copy rfl
    simp only [Server.step]
    cases hs : w.startOver C skew judge now at_ other copy with
    | none => rfl
    | some w' => exact (startOver_other C reach ne hs).2.1 x mine

/-- Saying that the group comes changes nothing else: not who is a member or
    an admin, not who is present, no setting, no open question, not where the
    group is. Neither this nor `on_arrival` is about the application's money,
    which the library does not hold. -/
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
      ⟨some here, w.key⟩ ∧
      (group C skew (w.state.chain gid ++ [a])).coming = [] := by
    rw [group_append, step_come _ _ _ _ come]
    rcases arrive_cases skew (group C skew (w.state.chain gid)) a.time a.signer
      ⟨some here, w.key⟩ with ⟨short, _⟩ | ⟨_, e⟩
    · have : (group C skew (w.state.chain gid)).brings a.signer
          ⟨some here, w.key⟩ = true := enough
      rw [short] at this; cases this
    · rw [e]
      exact ⟨judge_place skew _ _ (landed_no_place _ _ _), rfl⟩
  have since : w.since gid = some here := waits_since C hw gid here waits
  simp only [Server.step, takes, if_true]
  rw [same]
  unfold Server.arrived
  simp only [waits, after, there.1, there.2, beq_self_eq_true, List.isEmpty_nil,
    Bool.and_self, if_true]
  simp [Server.serves, place, after, there.1, since]

/-- With two admins in the history both have to say it. With one, that one is
    more than half. Which history that is, is that of the copy given. -/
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

/-! ## A copy is served at once only where its history puts it -/

/-- A copy given to a server is served at once only where the group's own
    history already puts it: at this address, with this server's key. Anywhere
    else the server waits. -/
theorem a_copy_alone_is_not_served {skew : Nat} {judge : Judge} {w w' : Server}
    {now : Nat} {here : Address} {gid : GroupId} {copy : List Op}
    (h : w.start C skew judge now here gid copy = some w') :
    w'.serves C skew gid = true ↔
      (group C skew (w'.state.chain gid)).place = ⟨some here, w.key⟩ := by
  obtain ⟨_, _, _, _, since, _, waits, _⟩ := start_some C h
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

/-! ## The questions that stay -/

/-- Every open question has its standing, and only approvals of those who vote
    on it. -/
def Clean (g : Group) : Prop :=
  ∀ p ∈ g.proposals, keeps g p = true ∧
    ∀ x ∈ p.approvals, x ∈ (if p.mutation.isElect then g.members else g.admins)

theorem clean_cleanup (g : Group) : Clean (cleanup g) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine ⟨(List.mem_filter.mp hq).2, fun x hx => ?_⟩
  exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2

/-- Going silent takes approvals away and takes no standing. -/
theorem clean_hush {g : Group} (c : Clean g) (t : Nat) (who : List Ident) :
    Clean (hush g t who).1 := by
  unfold hush
  split
  · exact c
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨stands, voters⟩ := c q hq
    refine ⟨?_, fun x hx => voters x (List.mem_filter.mp hx).1⟩
    unfold keeps at stands ⊢
    dsimp only
    split at stands
    · rename_i elect
      rw [if_pos elect]
      simp only [Bool.and_eq_true] at stands ⊢
      refine ⟨stands.1, List.isEmpty_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)⟩
      have none := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp stands.2) x hx
      intro here
      exact none (Bool.and_eq_true_iff.mp here).1
    · rename_i other
      rw [if_neg other]
      exact stands

theorem clean_enact {g : Group} (c : Clean g) (t : Nat) (p : Proposal) :
    Clean (enact g t p).1 := by
  unfold enact
  dsimp only
  split
  · exact clean_hush (clean_cleanup _) _ _
  · intro q hq
    exact c q (List.mem_filter.mp hq).1

theorem clean_enactFull (t : Nat) :
    ∀ (n : Nat) (acc : Group × List Happening), Clean acc.1 →
      Clean (enactFull t n acc).1 := by
  intro n
  induction n with
  | zero => intro _ c; exact c
  | succ n ih =>
    intro acc c
    unfold enactFull
    split
    · exact c
    · exact ih _ (clean_enact c t _)

theorem clean_judge (skew : Nat) (g : Group) (t : Nat) : Clean (judge skew g t).1 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact clean_enactFull t _ (cleanup g, []) (clean_cleanup g) q hq

/-- In a recorded group every open question has its standing, and only
    approvals of those who vote on it. -/
theorem clean {skew : Nat} (chain : List Action) : Clean (group C skew chain) := by
  suffices ∀ rev : List Action, Clean (group C skew rev.reverse) by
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
      · exact clean_judge skew _ _
    · rw [step_group _ _ _ _ (by simpa using come)]
      exact clean_judge skew _ _

/-- Which questions are open after the arrival: those that were, but for the
    ones about the place, which the group has left, and the elections of an
    admin, which stand only while no admin is heard. Each is what it was, with
    its identifier, its proposer, its change and its approvals, and no
    deadline. -/
theorem the_questions_that_stay {skew : Nat} {judge : Judge} {now : Nat} {s : State}
    {a : Action} (reach : Reachable C skew judge s)
    (ok : Admissible C skew judge now s a)
    (arrives : (group C skew (s.chain a.gid)).arrivesWith a = true) :
    (group C skew (s.chain a.gid ++ [a])).proposals =
      ((group C skew (s.chain a.gid)).proposals.filter fun p =>
        !p.mutation.isPlace && !p.mutation.isElect).map
        ({ · with due := Option.none }) := by
  have stands := clean C (skew := skew) (s.chain a.gid)
  have sound : Sound (group C skew (s.chain a.gid)) :=
    (inv_reachable C reach).sound a.gid
  have nodue := (on_arrival C reach ok arrives).2.2.2.2.2.2.2
  unfold Group.arrivesWith at arrives
  split at arrives
  case h_2 => cases arrives
  rename_i to key come
  generalize hg : group C skew (s.chain a.gid) = g at stands sound arrives
  have after : group C skew (s.chain a.gid ++ [a]) =
      { (Sovereign.judge skew (g.landed a.time ⟨some to, key⟩) a.time).1 with
        last := a.time, coming := [] } := by
    rw [group_append, step_come _ _ _ _ come, hg]
    rcases arrive_cases skew g a.time a.signer ⟨some to, key⟩
      with ⟨short, _⟩ | ⟨_, e⟩
    · rw [short] at arrives; cases arrives
    · exact e
  have full := landed_approves_nothing sound a.time ⟨some to, key⟩
    (hg ▸ nothing_stays_approved_by_all C _)
  have judged : (Sovereign.judge skew (g.landed a.time ⟨some to, key⟩) a.time).1 =
      { cleanup (g.landed a.time ⟨some to, key⟩) with
        proposals := (cleanup (g.landed a.time ⟨some to, key⟩)).proposals.map
          (mark skew (cleanup (g.landed a.time ⟨some to, key⟩)) a.time) } := by
    unfold Sovereign.judge
    rw [enactFull_none
      (acc := (cleanup (g.landed a.time ⟨some to, key⟩), [])) full]
  -- everybody is heard, so there is an admin present and no election stands
  have somebody : g.admins ≠ [] := by
    have enough : g.admins.length < 2 * (g.saidBy
        (g.coming ++ [(a.signer, ⟨some to, key⟩)]) ⟨some to, key⟩).length :=
      of_decide_eq_true arrives
    intro e
    rw [Group.saidBy, e] at enough
    simp at enough
  have all : (g.landed a.time ⟨some to, key⟩).presentAdmins = g.admins := by
    refine List.filter_eq_self.mpr fun x hx => ?_
    have member : g.members.contains x = true :=
      List.contains_iff_mem.mpr (sound.admins_members x hx)
    show (g.here x || g.members.contains x) = true
    rw [member, Bool.or_true]
  have stay : (cleanup (g.landed a.time ⟨some to, key⟩)).proposals =
      (g.proposals.filter fun p => !p.mutation.isPlace && !p.mutation.isElect).map
        ({ · with due := Option.none }) := by
    show (((g.proposals.filter (!·.mutation.isPlace)).map
      ({ · with due := Option.none })).filter
        (keeps (g.landed a.time ⟨some to, key⟩))).map _ = _
    rw [List.filter_map, List.map_map, List.filter_filter]
    have same : g.proposals.filter (fun p =>
        (keeps (g.landed a.time ⟨some to, key⟩) ∘
          fun q => { q with due := Option.none }) p && !p.mutation.isPlace) =
        g.proposals.filter fun p => !p.mutation.isPlace && !p.mutation.isElect := by
      refine List.filter_congr fun p hp => ?_
      have standing := (stands p hp).1
      cases elect : p.mutation.isElect
      · have admin : g.admins.contains p.proposer = true := by
          unfold keeps at standing
          rwa [elect] at standing
        have still : p.proposer ∈ g.admins := List.contains_iff_mem.mp admin
        simp [keeps, elect, still, Group.landed]
      · have : (g.landed a.time ⟨some to, key⟩).presentAdmins.isEmpty = false := by
          rw [all]; simpa using somebody
        simp [keeps, elect, this]
    rw [same]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨member, kind⟩ := List.mem_filter.mp hp
    have elect : p.mutation.isElect = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at kind
      exact kind.2
    have voters := (stands p member).2
    rw [elect] at voters
    have whole : p.approvals.filter g.admins.contains = p.approvals :=
      List.filter_eq_self.mpr fun x hx => List.contains_iff_mem.mpr (voters x hx)
    simp [Group.landed, elect, whole]
  have open_ : (group C skew (s.chain a.gid ++ [a])).proposals =
      (cleanup (g.landed a.time ⟨some to, key⟩)).proposals.map
        (mark skew (cleanup (g.landed a.time ⟨some to, key⟩)) a.time) := by
    rw [after, judged]
  -- none of them has a deadline, as the arrival says
  rw [open_, stay]
  rw [← stay]
  conv => rhs; rw [← List.map_id (cleanup (g.landed a.time ⟨some to, key⟩)).proposals]
  refine List.map_congr_left fun p hp => ?_
  have none : p.due = Option.none := by
    rw [stay] at hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    rfl
  have marked := nodue (mark skew (cleanup (g.landed a.time ⟨some to, key⟩)) a.time p)
    (by rw [open_]; exact List.mem_map_of_mem hp)
  cases p
  simp only at none
  subst none
  simp only [mark] at marked ⊢
  rw [marked]
  rfl

/-! ## What a waiting server takes -/

/-- A group still awaited once an action is recorded was awaited before. -/
theorem arrived_still_waits (skew : Nat) (v : Server) {gid : GroupId}
    {here : Address}
    (h : (Server.arrived C skew v gid).waits gid = some here) :
    v.waits gid = some here := by
  unfold Server.arrived at h
  cases before : v.waits gid with
  | none =>
    simp only [before] at h
    cases h
  | some there =>
    simp only [before] at h
    split at h
    · simp at h
    · exact before.symm.trans h

/-- A server waits only for a group it has a history of. That history may put
    the group here already: a server that broke down waits for its admins too
    (`Server.startOver`). -/
theorem waiting_has_a_history {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) :
    ∀ gid here, w.waits gid = some here → w.state.chain gid ≠ [] := by
  induction hw with
  | empty _ => intro _ _ h; cases h
  | @step w r hw ih =>
    intro gid here waits
    have grows := (server_step_prefix C (skew := skew) (judge := judge) w r gid)
    -- waited for before, it had a history, and a history only grows
    have kept : ∀ x, w.waits gid = some x →
        (w.step C skew judge r).state.chain gid ≠ [] := fun x before new =>
      ih gid x before (List.prefix_nil.mp (new ▸ grows))
    cases r with
    | host e => exact kept here waits
    | rotate r =>
      refine kept here ?_
      simp only [Server.step] at waits
      split at waits <;> exact waits
    | admit now a =>
      refine kept here ?_
      simp only [Server.step] at waits
      split at waits
      · by_cases e : gid = a.gid
        · subst e
          have before := arrived_still_waits C skew _ waits
          exact before
        · rw [arrived_waits C _ _ e] at waits
          exact waits
      · exact waits
    | start now at_ other copy =>
      cases hs : w.start C skew judge now at_ other copy with
      | none =>
        exact kept here (by simpa [Server.step, hs] using waits)
      | some w' =>
        obtain ⟨_, _, full, _, _, _, waits', _⟩ := start_some C hs
        have waits : w'.waits gid = some here := by
          simpa [Server.step, hs] using waits
        by_cases e : gid = other
        · subst e
          simpa [Server.step, hs] using full
        · rw [waits', upd_other _ _ e] at waits
          exact kept here waits
    | regain now other copy =>
      cases hs : w.regain C skew judge now other copy with
      | none => exact kept here (by simpa [Server.step, hs] using waits)
      | some w' =>
        have shape := (regain_some C hs).2.2.2.2
        refine kept here ?_
        rw [Server.step, hs, Option.getD_some, shape] at waits
        exact waits
    | startOver now at_ other copy =>
      cases hs : w.startOver C skew judge now at_ other copy with
      | none => exact kept here (by simpa [Server.step, hs] using waits)
      | some w' =>
        obtain ⟨_, _, full, _, _, _, waits', _⟩ := startOver_some C hs
        have waits : w'.waits gid = some here := by
          simpa [Server.step, hs] using waits
        by_cases e : gid = other
        · subst e
          simpa [Server.step, hs] using full
        · rw [waits', upd_other _ _ e] at waits
          exact kept here waits

/-- A coming an admin signed is recorded by the server that waits for it: in
    time, naming the last action of the group and of its signer, for this
    address and key, by an admin who has not said it yet. -/
theorem an_admins_coming_is_recorded {skew : Nat} {judge : Judge} {now : Nat}
    {w : Server} (hw : Lives C skew judge w) {a : Action} {here : Address}
    (waits : w.waits a.gid = some here)
    (coming : a.payload = .come here w.key)
    (signed : C.sigOk a = true)
    (signer_linked : tip C (w.state.kel a.signer) = some a.p)
    (head_linked : head C (w.state.chain a.gid) = a.prev)
    (after_last : (group C skew (w.state.chain a.gid)).last ≤ a.time)
    (not_ahead : a.time ≤ now) (timely : now ≤ a.time + skew)
    (admin : a.signer ∈ (group C skew (w.state.chain a.gid)).admins)
    (not_yet : (a.signer, ⟨some here, w.key⟩) ∉
      (group C skew (w.state.chain a.gid)).coming) :
    w.records C skew judge now a = true ∧
    (w.step C skew judge (.admit now a)).state.chain a.gid =
      w.state.chain a.gid ++ [a] := by
  have sound : Sound (group C skew (w.state.chain a.gid)) :=
    (inv_reachable C (lives_reachable C hw)).sound a.gid
  have is_coming : a.payload.isCome = true := by rw [coming]; rfl
  have admitted : Admissible C skew judge now w.state a := by
    refine ⟨signed, signer_linked, head_linked, ?_, ?_⟩
    · intro genesis
      rw [coming] at genesis
      cases genesis
    · have judged : (group C skew (w.state.chain a.gid)).judgedOn a =
          group C skew (w.state.chain a.gid) := by
        simp [Group.judgedOn, is_coming]
      have member : (group C skew (w.state.chain a.gid)).members.contains
          a.signer = true :=
        List.contains_iff_mem.mpr (sound.admins_members _ admin)
      have rules : membershipOk skew (madeFor w.state a.gid)
          ((group C skew (w.state.chain a.gid)).see a.signer a.time) a = true := by
        unfold membershipOk
        rw [coming]
        have unsaid : ¬ (a.signer, (⟨some here, w.key⟩ : Site)) ∈
            (group C skew (w.state.chain a.gid)).coming := not_yet
        simp [Group.see, admin, unsaid]
      have own : appOk judge (w.state.chain a.gid) a = true := by
        unfold appOk
        rw [coming]
      unfold groupOk
      dsimp only
      rw [judged, member, rules, own]
      simp [fresh, after_last, not_ahead, timely]
  have taken : w.takes C skew a = true := by
    simp [Server.takes, waits, coming]
  have admit_ : admit C skew judge now w.state a = some (w.state.append a) :=
    (admit_some C).mpr ⟨admitted, rfl⟩
  refine ⟨by simp [Server.records, taken, admit_], ?_⟩
  simp only [Server.step, if_pos taken]
  rw [(arrived_state C _ _ _).1]
  simp [step, admit_, State.append]

/-! ## A longer copy, before anybody has signed -/

theorem perform_copy_append {skew : Nat} {judge : Judge} {gid : GroupId}
    (ops more : List Op) (s : State) :
    perform_copy C skew judge gid (ops ++ more) s =
      (perform_copy C skew judge gid ops s).bind
        (perform_copy C skew judge gid more) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, perform_copy]
    split
    · rfl
    · split
      · exact ih s
      · rw [Option.bind_assoc]
        exact congrArg _ (funext ih)


/-- A copy once performed is performed again, on any later state, and adds
    nothing. -/
theorem perform_copy_again {skew : Nat} {judge : Judge} {gid : GroupId} :
    ∀ (ops : List Op) (s t u : State),
      perform_copy C skew judge gid ops s = some t →
      (∀ i, t.kel i <+: u.kel i) → (∀ g, t.chain g <+: u.chain g) →
      perform_copy C skew judge gid ops u = some u := by
  intro ops
  induction ops with
  | nil => intros; rfl
  | cons op ops ih =>
    intro s t u h kels chains
    have whole := steps_prefix C (perform_copy_steps C _ _ _ h)
    unfold perform_copy at h
    split at h
    · cases h
    rename_i concerns
    have concerns_ : op.concerns u gid = true := by
      simp only [Bool.not_eq_true, Bool.not_eq_false'] at concerns
      cases op with
      | host e => exact concerns
      | admit now a => exact concerns
      | rotate r =>
        simp only [Op.concerns, beq_iff_eq] at concerns ⊢
        exact home_prefix ((whole.1 _).trans (kels _)) concerns
    have held_ : op.held u = true ∧
        ∃ s', perform_copy C skew judge gid ops s' = some t := by
      split at h
      · rename_i held
        refine ⟨?_, s, h⟩
        cases op with
        | host e =>
          simp only [Op.held, List.contains_iff_mem] at held ⊢
          exact ((whole.1 _).trans (kels _)).subset held
        | rotate r =>
          simp only [Op.held, List.contains_iff_mem] at held ⊢
          exact ((whole.1 _).trans (kels _)).subset held
        | admit now a =>
          simp only [Op.held, List.contains_iff_mem] at held ⊢
          exact ((whole.2 _).trans (chains _)).subset held
      · obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp h
        have rest := steps_prefix C (perform_copy_steps C _ _ _ ht)
        refine ⟨?_, v, ht⟩
        cases op with
        | host e =>
          obtain ⟨_, rfl⟩ := host_some C hv
          simp only [Op.held, List.contains_iff_mem]
          exact ((rest.1 _).trans (kels _)).subset (by simp)
        | rotate r =>
          obtain ⟨_, rfl⟩ := rotate_some C hv
          simp only [Op.held, List.contains_iff_mem]
          exact ((rest.1 _).trans (kels _)).subset (by simp)
        | admit now a =>
          obtain ⟨_, rfl⟩ := (admit_some C).mp hv
          simp only [Op.held, List.contains_iff_mem]
          exact ((rest.2 _).trans (chains _)).subset (by simp [State.append])
    obtain ⟨held, s', hs'⟩ := held_
    unfold perform_copy
    simp only [concerns_, held, Bool.not_true, Bool.false_eq_true, if_false,
      if_true]
    exact ih s' t u hs' kels chains

theorem upd_again {β : Type} (f : Nat → β) (i : Nat) (v w : β) :
    upd (upd f i v) i w = upd f i w := by
  funext j
  unfold upd
  split <;> rfl

/-- A server that was given a copy, waits for the group and has no signature to
    come here yet takes a longer copy: it answers and ends exactly as a server
    that holds nothing and is given the longer copy. -/
theorem a_waiting_server_takes_the_longer_copy {skew : Nat} {judge : Judge}
    {key : ServerKey} {gid : GroupId} {before now : Nat}
    {there here : Address} {first more : List Op} {w : Server}
    (given : (Server.empty key).start C skew judge before there gid first =
      some w)
    (waits : w.waits gid ≠ none) (unsigned : w.signedFor C skew gid = false) :
    w.start C skew judge now here gid (first ++ more) =
      (Server.empty key).start C skew judge now here gid (first ++ more) := by
  have nothing : State.empty.without gid = State.empty := by
    unfold State.without State.empty
    simp [home]
  have shape := start_some C given
  have copied : perform_copy C skew judge gid first State.empty =
      some w.state := by
    have := shape.2.1
    have absent : (if (Server.empty key).state.chain gid = [] then
        (Server.empty key).state.without gid else (Server.empty key).state) =
        State.empty := by
      rw [if_pos (show (Server.empty key).state.chain gid = [] from rfl)]
      exact nothing
    rwa [absent] at this
  have full : w.state.chain gid ≠ [] := shape.2.2.1
  have since : w.since = upd (Server.empty key).since gid (some there) :=
    shape.2.2.2.2.1
  have same_key : w.key = key := shape.2.2.2.2.2.1
  have waited : w.waits = upd (Server.empty key).waits gid (w.waits gid) := by
    have := shape.2.2.2.2.2.2.1
    rw [this, upd_same]
  have old : w.serves C skew gid = false := by
    cases h : w.waits gid with
    | none => exact absurd h waits
    | some x => simp [Server.serves, h]
  have left : w.left = upd (Server.empty key).left gid false :=
    shape.2.2.2.2.2.2.2.2.1
  have never : w.departed C skew gid = false := by
    cases h : w.waits gid with
    | none => exact absurd h waits
    | some x => simp [Server.departed, h, left]
  have never_ : (Server.empty key).departed C skew gid = false := rfl
  have fresh_ : (Server.empty key).signedFor C skew gid = false := rfl
  have replay : perform_copy C skew judge gid (first ++ more) w.state =
      perform_copy C skew judge gid (first ++ more) State.empty := by
    rw [perform_copy_append, perform_copy_append, copied,
      perform_copy_again C first State.empty w.state w.state copied
        (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)]
  have not_absent : (w.state.chain gid).isEmpty = false := by
    simpa using full
  unfold Server.start
  simp only [not_absent, old, unsigned, fresh_, same_key, never, never_,
    show (Server.empty key).key = key from rfl,
    show (Server.empty key).state = State.empty from rfl,
    nothing, Bool.not_false, Bool.and_false, Bool.false_and,
    Bool.false_or, Bool.false_eq_true, if_false, replay]
  refine congrArg _ (funext fun t => ?_)
  split
  · rw [since, waited, left]
    simp only [upd_again]
  · rfl

/-- And whatever was recorded at the waiting server meanwhile: a copy that
    extends its history gives the history, the address and the wait that a
    server which holds nothing gets from it. No key change is lost. -/
theorem a_longer_copy_ends_as_a_first_start {skew : Nat} {judge : Judge}
    {w w' f : Server} (hw : Lives C skew judge w) {gid : GroupId} {now : Nat}
    {waited here : Address} {copy : List Op}
    (waits : w.waits gid = some waited)
    (second : w.start C skew judge now here gid copy = some w')
    (first : (Server.empty w.key).start C skew judge now here gid copy = some f)
    (longer : w.state.chain gid <+: f.state.chain gid) :
    w'.state.chain gid = f.state.chain gid ∧
    w'.since gid = f.since gid ∧ w'.waits gid = f.waits gid ∧
    ∀ i, w.state.kel i <+: w'.state.kel i := by
  have hf : Lives C skew judge f := by
    have := Lives.step (C := C) (skew := skew) (judge := judge)
      (.start now here gid copy) (.empty w.key)
    simpa [Server.step, first] using this
  have one := start_some C first
  have two := start_some C second
  have full := waiting_has_a_history C hw gid waited waits
  have same : w'.state.chain gid = f.state.chain gid := by
    refine (nothing_lost C hf hw (fun a => ?_) (fun a h => longer.subset h)
      second).1
    rw [perform_copy_actions C _ _ _ one.2.1 a]
    have : ¬ a ∈ (if (Server.empty w.key).state.chain gid = [] then
        (Server.empty w.key).state.without gid
        else (Server.empty w.key).state).chain gid := by
      split <;> exact List.not_mem_nil
    simp [this]
  refine ⟨same, ?_, ?_, ?_⟩
  · rw [two.2.2.2.2.1, one.2.2.2.2.1, upd_same, upd_same]
  · rw [two.2.2.2.2.2.2.1, one.2.2.2.2.2.2.1, upd_same, upd_same, same]
    rfl
  · have copied := two.2.1
    rw [if_neg full] at copied
    exact (steps_prefix C (perform_copy_steps C _ _ _ copied)).1

/-! ## A server that the group left -/

/-- A server that a group has left takes no copy that lacks an action it has
    recorded of the group. -/
theorem a_left_server_takes_no_less {skew : Nat} {judge : Judge} {w : Server}
    {gid : GroupId} (gone : w.departed C skew gid = true) {copy : List Op}
    (less : w.covered gid copy = false) (now : Nat) (here : Address) :
    w.start C skew judge now here gid copy = none ∧
    w.step C skew judge (.start now here gid copy) = w := by
  have refused : w.start C skew judge now here gid copy = none := by
    simp [Server.start, gone, less]
  exact ⟨refused, by simp [Server.step, refused]⟩

/-- A change of key made at a server a group left, or anything else it holds of
    an identity, is kept when the server takes a copy of the group: what the copy
    brings is added to it. -/
theorem a_left_server_keeps_key_changes {skew : Nat} {judge : Judge} {w w' : Server}
    {now : Nat} {here : Address} {gid : GroupId} {copy : List Op}
    (gone : w.departed C skew gid = true)
    (took : w.start C skew judge now here gid copy = some w') (x : Ident) :
    w.state.kel x <+: w'.state.kel x := by
  have held : w.state.chain gid ≠ [] := by
    intro empty
    simp [Server.departed, empty] at gone
  have copied := (start_some C took).2.1
  rw [if_neg held] at copied
  exact (steps_prefix C (perform_copy_steps C _ _ _ copied)).1 x

theorem enact_placed (g : Group) (i : Nat) (p : Proposal)
    (placed : g.place.address.isSome) : (enact g i p).1.place.address.isSome := by
  unfold enact
  dsimp only
  split
  · simp only [lapse_place]
    cases hm : p.mutation <;> simp_all [Mutation.apply, cleanup, Group.see]
  · exact placed

theorem Decides.placed {due : Proposal → Prop} {g h : Group} (d : Decides due g h)
    (placed : g.place.address.isSome) : h.place.address.isSome := by
  induction d with
  | refl => exact placed
  | silence i who _ ih => exact ih (by rwa [hush_place])
  | vote i p _ _ _ ih => exact ih (enact_placed _ i p placed)

/-- Once a group has been put somewhere, nothing but a founding leaves it with
    no address. -/
theorem step_placed (idOf : Action → Digest) (skew : Nat) (g : Group) (a : Action)
    (later : a.payload.isGenesis = false) (placed : g.place.address.isSome) :
    (g.step idOf skew a).group.place.address.isSome := by
  by_cases come : a.payload.isCome = true
  · obtain ⟨to, key, ha⟩ := is_come come
    rw [step_come _ _ _ _ ha]
    rcases arrive_cases skew g a.time a.signer ⟨some to, key⟩
      with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact placed
    · show (judge skew (g.landed a.time ⟨some to, key⟩) a.time).1.place.address.isSome
      rw [judge_place skew _ _ (landed_no_place g _ _)]
      rfl
  · rw [step_group _ _ _ _ (by simpa using come)]
    show (judge skew (direct (idOf a) (g.ready a) a) a.time).1.place.address.isSome
    refine (judge_decides _ a.time).placed ?_
    have own : (direct (idOf a) (g.ready a) a).place = (g.ready a).place := by
      unfold direct
      cases hp : a.payload <;> simp_all [Payload.isGenesis, Group.see]
    show (direct (idOf a) (g.ready a) a).place.address.isSome
    rw [own]
    exact (advance_decides g a.time).placed placed

theorem steps_placed {skew : Nat} {judge : Judge} {s t : State}
    (later : Steps C skew judge s t) (gid : GroupId)
    (placed : (place C skew s gid).isSome) : (place C skew t gid).isSome := by
  induction later with
  | refl => exact placed
  | @tail t op _ ih =>
    have before := ih
    cases op with
    | host e =>
      simp only [step]
      cases h : host C t e with
      | none => exact before
      | some t' => obtain ⟨_, rfl⟩ := host_some C h; exact before
    | rotate r =>
      simp only [step]
      cases h : rotate C t r with
      | none => exact before
      | some t' => obtain ⟨_, rfl⟩ := rotate_some C h; exact before
    | admit now a =>
      simp only [step]
      cases h : admit C skew judge now t a with
      | none => exact before
      | some t' =>
        obtain ⟨adm, rfl⟩ := (admit_some C).mp h
        by_cases same : a.gid = gid
        · have founded : t.chain gid ≠ [] := by
            intro empty
            rw [place, empty] at before
            cases before
          have not_founding : a.payload.isGenesis = false := by
            refine Bool.eq_false_iff.mpr fun genesis => founded ?_
            rw [← same]
            exact (adm.2.2.2.1 genesis).1
          have after : (t.append a).chain gid = t.chain gid ++ [a] := by
            simp [State.append, same]
          show (group C skew ((t.append a).chain gid)).place.address.isSome
          rw [after, group_append]
          exact step_placed _ _ _ _ not_founding before
        · have after : (t.append a).chain gid = t.chain gid := by
            simp [State.append, upd_other _ _ (Ne.symm same)]
          show (group C skew ((t.append a).chain gid)).place.address.isSome
          rw [after]
          exact before

theorem arrived_left (skew : Nat) (w : Server) (gid : GroupId) :
    (Server.arrived C skew w gid).left = w.left := by
  unfold Server.arrived
  split
  · split <;> rfl
  · rfl

/-- Nobody can make a server that a group left forget where it went. Whatever
    anybody asks of it, until the group has arrived here again it says where the
    group went: where the history it holds puts it, a history that only grows. -/
theorem a_left_server_does_not_forget {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) {gid : GroupId}
    (told : (w.wentTo C skew gid).isSome) (r : Request) :
    let w' := w.step C skew judge r
    w'.serves C skew gid = true ∨
      ((w'.wentTo C skew gid).isSome ∧
        w'.wentTo C skew gid = place C skew w'.state gid ∧
        w.state.chain gid <+: w'.state.chain gid) := by
  intro w'
  have gone : w.departed C skew gid = true := by
    refine Classical.byContradiction fun no => ?_
    rw [Server.wentTo, if_neg no] at told
    cases told
  have placed : (place C skew w.state gid).isSome := by
    simpa [Server.wentTo, gone] using told
  have held : w.state.chain gid ≠ [] := by
    intro empty
    simp [Server.departed, empty] at gone
  have still : w.waits gid ≠ none → w.left gid = true := by
    intro waits
    unfold Server.departed at gone
    rw [Bool.and_eq_true] at gone
    cases h : w.waits gid with
    | none => exact absurd h waits
    | some x => simpa [h] using gone.2
  have grows : w.state.chain gid <+: w'.state.chain gid :=
    server_step_prefix C w r gid
  -- the history of the group is the one that was here, or follows from it
  have follows : w'.state.chain gid = w.state.chain gid ∨
      Steps C skew judge w.state w'.state := by
    show (w.step C skew judge r).state.chain gid = _ ∨
      Steps C skew judge w.state (w.step C skew judge r).state
    cases r with
    | host e => exact .inr (.tail (.host e) (.refl _))
    | rotate r =>
      simp only [Server.step]; split
      · exact .inr (.tail (.rotate r) (.refl _))
      · exact .inl rfl
    | admit now a =>
      simp only [Server.step]; split
      · rw [(arrived_state C _ _ _).1]
        exact .inr (.tail (.admit now a) (.refl _))
      · exact .inl rfl
    | start now here other copy =>
      simp only [Server.step]
      cases hs : w.start C skew judge now here other copy with
      | none => exact .inl rfl
      | some v =>
        have copied := (start_some C hs).2.1
        by_cases e : other = gid
        · subst e
          rw [if_neg held] at copied
          exact .inr (perform_copy_steps C _ _ _ copied)
        · have reach := lives_reachable C hw
          have base : Inv C skew (if w.state.chain other = [] then
              w.state.without other else w.state) := by
            split
            · rename_i absent
              exact inv_reachable C (without_reachable C reach absent)
            · exact inv_reachable C reach
          have same := (perform_copy_only C (Ne.symm e) _ _ _ base copied).1
          refine .inl (same.trans ?_)
          split <;> rfl
    | regain now other copy =>
      simp only [Server.step]
      cases hs : w.regain C skew judge now other copy with
      | none => exact .inl rfl
      | some v =>
        exact .inr (perform_copy_steps C _ _ _ (regain_some C hs).2.2.1)
    | startOver now at_ other copy =>
      simp only [Server.step]
      cases hs : w.startOver C skew judge now at_ other copy with
      | none => exact .inl rfl
      | some v =>
        have ne : gid ≠ other := by
          rintro rfl; rw [startOver_held C held] at hs; cases hs
        exact .inl (startOver_other C (lives_reachable C hw) ne hs).1
  have placed' : (place C skew w'.state gid).isSome := by
    rcases follows with same | later
    · show (group C skew (w'.state.chain gid)).place.address.isSome
      rw [same]; exact placed
    · exact steps_placed C later gid placed
  -- and a server that still waits for it remembers that it had left
  have waiting : w'.waits gid ≠ none → w'.left gid = true := by
    show (w.step C skew judge r).waits gid ≠ none →
      (w.step C skew judge r).left gid = true
    cases r with
    | host e => exact still
    | rotate r => simp only [Server.step]; split <;> exact still
    | admit now a =>
      simp only [Server.step]; split
      · intro waits
        rw [arrived_left]
        refine still fun before => waits ?_
        by_cases e : gid = a.gid
        · subst e
          simp [Server.arrived, before]
        · rw [arrived_waits C _ _ e]; exact before
      · exact still
    | start now here other copy =>
      simp only [Server.step]
      cases hs : w.start C skew judge now here other copy with
      | none => exact still
      | some v =>
        have shape := start_some C hs
        have waits' : v.waits = upd w.waits other _ := shape.2.2.2.2.2.2.1
        have left' : v.left = upd w.left other (w.departed C skew other) :=
          shape.2.2.2.2.2.2.2.2.1
        intro waits
        show v.left gid = true
        by_cases e : gid = other
        · subst e
          rw [left', upd_same]; exact gone
        · rw [left', upd_other _ _ e]
          refine still fun before => waits ?_
          show v.waits gid = none
          rw [waits', upd_other _ _ e]; exact before
    | regain now other copy =>
      simp only [Server.step]
      cases hs : w.regain C skew judge now other copy with
      | none => exact still
      | some v =>
        rw [Option.getD_some, (regain_some C hs).2.2.2.2]
        exact still
    | startOver now at_ other copy =>
      simp only [Server.step]
      cases hs : w.startOver C skew judge now at_ other copy with
      | none => exact still
      | some v =>
        have ne : gid ≠ other := by
          rintro rfl; rw [startOver_held C held] at hs; cases hs
        obtain ⟨_, _, _, z, l⟩ := startOver_other C (lives_reachable C hw) ne hs
        rw [Option.getD_some, z, l]
        exact still
  have held' : w'.state.chain gid ≠ [] := fun empty =>
    held (List.prefix_nil.mp (empty ▸ grows))
  by_cases served : w'.serves C skew gid = true
  · exact .inl served
  · have departed : w'.departed C skew gid = true := by
      unfold Server.departed
      rw [Bool.and_eq_true]
      refine ⟨by simpa using held', ?_⟩
      cases h : w'.waits gid with
      | none => simpa using served
      | some x => exact waiting (by rw [h]; exact Option.some_ne_none x)
    have says : w'.wentTo C skew gid = place C skew w'.state gid := by
      simp [Server.wentTo, departed]
    exact .inr ⟨says ▸ placed', says, grows⟩

/-- A server that knew nothing of a group says nothing of where it went: a first
    start is what it was. -/
theorem a_first_start_says_nothing_of_having_left {skew : Nat} {judge : Judge}
    {key : ServerKey} {gid : GroupId} {now : Nat} {here : Address}
    {copy : List Op} {w : Server}
    (given : (Server.empty key).start C skew judge now here gid copy = some w) :
    w.wentTo C skew gid = none := by
  have shape := start_some C given
  have since : w.since = upd (Server.empty key).since gid (some here) :=
    shape.2.2.2.2.1
  have waits : w.waits = upd (Server.empty key).waits gid
      (if (group C skew (w.state.chain gid)).place == ⟨some here, key⟩ then none
       else some here) := shape.2.2.2.2.2.2.1
  have left : w.left = upd (Server.empty key).left gid false :=
    shape.2.2.2.2.2.2.2.2.1
  have never : w.departed C skew gid = false := by
    unfold Server.departed
    cases h : w.waits gid with
    | some x => simp [left]
    | none =>
      have there : (group C skew (w.state.chain gid)).place = ⟨some here, key⟩ := by
        rw [waits, upd_same] at h
        split at h
        · rename_i yes; simpa using yes
        · cases h
      have served : w.serves C skew gid = true := by
        simp [Server.serves, h, since, place, there]
      simp [served]
  simp [Server.wentTo, never]

/-! ## Once somebody has signed -/

/-- Once signatures to come here are recorded, no copy of the group is taken,
    and nothing changes. -/
theorem no_copy_once_signed {skew : Nat} {judge : Judge} {w : Server}
    {gid : GroupId} (signed : w.signedFor C skew gid = true) (now : Nat)
    (here : Address) (copy : List Op) :
    w.start C skew judge now here gid copy = none ∧
    w.step C skew judge (.start now here gid copy) = w := by
  have refused : w.start C skew judge now here gid copy = none := by
    simp [Server.start, signed]
  exact ⟨refused, by simp [Server.step, refused]⟩

/-- A recorded coming leaves the group waiting with a signature to come here, or
    brings it. -/
theorem a_recorded_coming_is_signed_for {skew : Nat} {judge : Judge} {now : Nat}
    {w : Server} {a : Action} {here : Address}
    (waits : w.waits a.gid = some here)
    (yes : w.records C skew judge now a = true) :
    (w.step C skew judge (.admit now a)).waits a.gid = none ∨
    (w.step C skew judge (.admit now a)).signedFor C skew a.gid = true := by
  simp only [Server.records, Bool.and_eq_true] at yes
  obtain ⟨taken, some_⟩ := yes
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp some_
  obtain ⟨admitted, rfl⟩ := (admit_some C).mp hs'
  have coming : a.payload = .come here w.key := by
    simpa [Server.takes, waits] using taken
  have after : (step C skew judge w.state (.admit now a)).chain a.gid =
      w.state.chain a.gid ++ [a] := by
    simp [step, hs', State.append]
  simp only [Server.step, if_pos taken, Server.arrived, waits]
  split
  · left; simp
  · rename_i away
    right
    simp only [Server.signedFor, waits]
    rw [after] at away ⊢
    rw [group_append, step_come _ _ _ _ coming] at away ⊢
    rcases arrive_cases skew (group C skew (w.state.chain a.gid)) a.time
      a.signer ⟨some here, w.key⟩ with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at away ⊢
    · simp
    · have no_place : ∀ p ∈ ((group C skew (w.state.chain a.gid)).landed a.time
          ⟨some here, w.key⟩).proposals, p.mutation.isPlace = false := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        simpa using (List.mem_filter.mp hq).2
      refine absurd ?_ away
      show ((Sovereign.judge skew _ a.time).1.place == _ && _) = true
      rw [judge_place skew _ _ no_place]
      simp [Group.landed]

/-- The signatures stay until the group arrives, whatever is asked of the
    server: so from the first one no other copy is taken. -/
theorem signatures_stay_until_it_arrives {skew : Nat} {judge : Judge}
    {w : Server} (hw : Lives C skew judge w) {gid : GroupId}
    (signed : w.signedFor C skew gid = true) (r : Request) :
    (w.step C skew judge r).waits gid = none ∨
    (w.step C skew judge r).signedFor C skew gid = true := by
  obtain ⟨here, waits⟩ : ∃ here, w.waits gid = some here := by
    cases h : w.waits gid with
    | none => simp [Server.signedFor, h] at signed
    | some x => exact ⟨x, rfl⟩
  have keep : ∀ w' : Server, w'.state.chain gid = w.state.chain gid →
      w'.waits gid = w.waits gid → w'.key = w.key →
      w'.signedFor C skew gid = true := by
    intro w' c z k
    unfold Server.signedFor at signed ⊢
    rw [z, c, k]
    exact signed

  cases r with
  | host e =>
    right
    refine keep _ ?_ rfl rfl
    simp only [Server.step, step]
    cases h : host C w.state e with
    | none => rfl
    | some s' => obtain ⟨_, rfl⟩ := host_some C h; rfl
  | rotate r =>
    right
    refine keep _ ?_ ?_ (server_step_key C w _)
    · simp only [Server.step]
      split
      · simp only [step]
        cases h : rotate C w.state r with
        | none => rfl
        | some s' => obtain ⟨_, rfl⟩ := rotate_some C h; rfl
      · rfl
    · simp only [Server.step]; split <;> rfl
  | admit now a =>
    by_cases e : a.gid = gid
    · subst e
      by_cases yes : w.records C skew judge now a = true
      · exact a_recorded_coming_is_signed_for C waits yes
      · by_cases taken : w.takes C skew a = true
        · have refused : admit C skew judge now w.state a = none := by
            simpa [Server.records, taken] using yes
          have same : step C skew judge w.state (.admit now a) = w.state := by
            simp [step, refused]
          have eq : { w with state := step C skew judge w.state (.admit now a) }
              = w := by rw [same]
          simp only [Server.step, if_pos taken, eq, Server.arrived, waits]
          split
          · left; simp
          · right; exact signed
        · right
          simp only [Server.step, if_neg taken]
          exact signed
    · have e' : gid ≠ a.gid := fun h => e h.symm
      right
      refine keep _ ?_ ?_ (server_step_key C w _)
      · simp only [Server.step]
        split
        · rw [(arrived_state C _ _ _).1]
          simp only [step]
          cases h : admit C skew judge now w.state a with
          | none => rfl
          | some s' =>
            obtain ⟨_, rfl⟩ := (admit_some C).mp h
            exact upd_other _ _ e'
        · rfl
      · simp only [Server.step]
        split
        · rw [arrived_waits C _ _ e']
        · rfl
  | start now at_ other copy =>
    right
    by_cases e : other = gid
    · subst e
      rw [(no_copy_once_signed C signed now at_ copy).2]
      exact signed
    · have e' : gid ≠ other := fun h => e h.symm
      simp only [Server.step]
      cases hs : w.start C skew judge now at_ other copy with
      | none => exact signed
      | some w' =>
        have shape := start_some C hs
        refine keep _ ?_ ?_ shape.2.2.2.2.2.1
        · have inv := inv_reachable C (lives_reachable C hw)
          have base : Inv C skew (if w.state.chain other = [] then
              w.state.without other else w.state) := by
            split
            · rename_i absent
              exact inv_reachable C
                (without_reachable C (lives_reachable C hw) absent)
            · exact inv
          have same := (perform_copy_only C e' _ _ _ base shape.2.1).1
          have : (if w.state.chain other = [] then w.state.without other
              else w.state).chain gid = w.state.chain gid := by
            split <;> rfl
          exact same.trans this
        · show w'.waits gid = w.waits gid
          rw [shape.2.2.2.2.2.2.1]
          exact upd_other _ _ e'
  | regain now other copy =>
    right
    simp only [Server.step]
    cases hs : w.regain C skew judge now other copy with
    | none => exact signed
    | some w' =>
      have shape := (regain_some C hs).2.2.2.2
      refine keep _ (regain_other C hw hs (waiting_not_served C waits)).2.1 ?_ ?_
      · rw [Option.getD_some, shape]
      · rw [Option.getD_some, shape]
  | startOver now at_ other copy =>
    right
    have held : w.state.chain gid ≠ [] := by
      intro empty
      simp only [Server.signedFor, waits, empty] at signed
      cases signed
    simp only [Server.step]
    cases hs : w.startOver C skew judge now at_ other copy with
    | none => exact signed
    | some w' =>
      have ne : gid ≠ other := by
        rintro rfl; rw [startOver_held C held] at hs; cases hs
      obtain ⟨c, _, _, z, _⟩ := startOver_other C (lives_reachable C hw) ne hs
      exact keep _ c z (startOver_some C hs).2.2.2.2.2.1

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
  simpa using first.symm.trans second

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
