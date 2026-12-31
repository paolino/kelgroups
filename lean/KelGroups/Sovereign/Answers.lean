/-
  KelGroups.Sovereign.Answers — what a server says, signed, and what the members
  can prove with it.

  A server decides nothing, and it can still keep something back: an action it
  was given, or the end of a history. So it signs what it says. There are two
  things to say: which action is the last of a group and how many there are,
  which is also the answer to an action it has recorded, and that it refused an
  action, on which history. A server that keeps to one history never says two
  things that do not go together; so two such answers, or an answer and a
  history that do not go together, are the proof that it did not.

  A server that does not answer signs nothing, and nothing here proves that.
-/
import KelGroups.Sovereign.Majority
import KelGroups.Sovereign.Place

namespace KelGroups.Sovereign

open KERI.Crypto

variable (C : Assumptions)

/-- What a server says, to be signed with its key. -/
inductive Answer where
  /-- At this time the group has so many actions, and this is the last. -/
  | last (gid : GroupId) (count : Nat) (head : Option Digest) (at_ : Nat)
  /-- At this time this action is refused, on the history that ends here, with
      the signer's own history ending there. -/
  | refused (a : Action) (head : Option Digest) (tip : Option Digest) (at_ : Nat)
  deriving DecidableEq, Repr

/-- Which action is the last of a group. -/
def Server.tells (w : Server) (gid : GroupId) (now : Nat) : Answer :=
  .last gid (w.state.chain gid).length (head C (w.state.chain gid)) now

/-- Whether the server records the action, given to it at this time. -/
def Server.records (skew : Nat) (judge : Judge) (w : Server) (now : Nat) (a : Action) : Bool :=
  w.takes C skew a && (admit C skew judge now w.state a).isSome

/-- The answer to an action somebody delivers: its own signer or another. -/
def Server.answer (skew : Nat) (judge : Judge) (w : Server) (now : Nat) (a : Action) : Answer :=
  if w.records C skew judge now a then (w.step C skew judge (.admit now a)).tells C a.gid now
  else .refused a (head C (w.state.chain a.gid)) (tip C (w.state.kel a.signer)) now

/-! ## One history -/

/-- `Goes w t w' t'`: the server went from `w`, at time `t`, to `w'`, at time
    `t'`, and its clock never went back. -/
inductive Goes (skew : Nat) (judge : Judge) : Server → Nat → Server → Nat → Prop
  | refl (w : Server) (t : Nat) : Goes skew judge w t w t
  | step {w w' : Server} {t t' t'' : Nat} (r : Request) :
      Goes skew judge w t w' t' → t' ≤ t'' → Goes skew judge w t (w'.step C skew judge r) t''

/-- A step of a server only adds to the history of a group. -/
theorem server_step_prefix {skew : Nat} {judge : Judge} (w : Server) (r : Request)
    (gid : GroupId) : w.state.chain gid <+: (w.step C skew judge r).state.chain gid := by
  cases r with
  | host e => exact (step_prefix C skew judge w.state (.host e)).2 gid
  | rotate r =>
    simp only [Server.step]; split
    · exact (step_prefix C skew judge w.state (.rotate r)).2 gid
    · exact List.prefix_refl _
  | admit now a =>
    simp only [Server.step]; split
    · rw [(arrived_state C _ _ _).1]
      exact (step_prefix C skew judge w.state (.admit now a)).2 gid
    · exact List.prefix_refl _
  | start now here g copy =>
    simp only [Server.step]
    cases hs : w.start C skew judge now here g copy with
    | none => exact List.prefix_refl _
    | some w' =>
      obtain ⟨_, ht, _⟩ := start_some C hs
      have := (steps_prefix C (perform_copy_steps C _ _ _ ht)).2 gid
      split at this
      · exact this
      · exact this
  | regain now g copy =>
    simp only [Server.step]
    cases hs : w.regain C skew judge now g copy with
    | none => exact List.prefix_refl _
    | some w' =>
      exact (steps_prefix C (perform_copy_steps C _ _ _ (regain_some C hs).2.2.1)).2 gid
  | startOver now here g copy =>
    simp only [Server.step]
    cases hs : w.startOver C skew judge now here g copy with
    | none => exact List.prefix_refl _
    | some w' =>
      exact (steps_prefix C (perform_copy_steps C _ _ _ (startOver_some C hs).2.1)).2 gid

theorem server_step_key {skew : Nat} {judge : Judge} (w : Server) (r : Request) :
    (w.step C skew judge r).key = w.key := by
  cases r with
  | host e => rfl
  | rotate r => simp only [Server.step]; split <;> rfl
  | admit now a =>
    simp only [Server.step]; split
    · exact (arrived_state C _ _ _).2.2
    · rfl
  | start now here g copy =>
    simp only [Server.step]
    cases hs : w.start C skew judge now here g copy with
    | none => rfl
    | some w' => exact (start_some C hs).2.2.2.2.2.1
  | regain now g copy =>
    simp only [Server.step]
    cases hs : w.regain C skew judge now g copy with
    | none => rfl
    | some w' => rw [Option.getD_some, (regain_some C hs).2.2.2.2]
  | startOver now here g copy =>
    simp only [Server.step]
    cases hs : w.startOver C skew judge now here g copy with
    | none => rfl
    | some w' => exact (startOver_some C hs).2.2.2.2.2.1

theorem later_prefix {skew : Nat} {judge : Judge} {w w' : Server} {t t' : Nat}
    (h : Goes C skew judge w t w' t') (gid : GroupId) :
    w.state.chain gid <+: w'.state.chain gid := by
  induction h with
  | refl => exact List.prefix_refl _
  | step r _ _ ih => exact ih.trans (server_step_prefix C _ r gid)

theorem later_time {skew : Nat} {judge : Judge} {w w' : Server} {t t' : Nat}
    (h : Goes C skew judge w t w' t') : t ≤ t' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ hle ih => exact Nat.le_trans ih hle

/-! ## Two answers that do not go together -/

/-- Two answers about the last action of a group that one history cannot give:
    another action at the same place, or fewer actions later on. -/
def Answer.clash : Answer → Answer → Bool
  | .last g n d t, .last g' n' d' t' =>
    g == g' && ((n == n' && d != d') || (decide (t < t') && decide (n' < n)) ||
      (decide (t' < t) && decide (n < n')))
  | _, _ => false

/-- An answer and a history that is shown for the same group, as what it was or
    as what came after: the place it speaks of has another action, or is not
    there. -/
def Answer.contradicts (gid : GroupId) (shown : List Action) : Answer → Bool
  | .last g n d _ => g == gid && (decide (shown.length < n) || head C (shown.take n) != d)
  | .refused .. => false

/-- An answer with the key it is signed with. -/
structure Said where
  key : ServerKey
  answer : Answer
  deriving DecidableEq, Repr

def Server.says (w : Server) (gid : GroupId) (now : Nat) : Said := ⟨w.key, w.tells C gid now⟩

/-- Whether a member who has this history of a group takes the answer as one of
    the group's server: it is signed with the key the group accepts there. -/
def Said.counts (skew : Nat) (shown : List Action) (x : Said) : Bool :=
  (group C skew shown).place.key == x.key

/-- What a server says is the last action stays at its place for ever. -/
theorem said_stays {skew : Nat} {judge : Judge} {w w' : Server} {t t' : Nat}
    (h : Goes C skew judge w t w' t') (gid : GroupId) :
    (w.tells C gid t).contradicts C gid (w'.state.chain gid) = false := by
  obtain ⟨rest, e⟩ := later_prefix C h gid
  simp [Server.tells, Answer.contradicts, ← e]

/-- A server that keeps to one history never gives two answers that do not go
    together. So two such answers with its signature prove that it did not. -/
theorem honest_never_clashes {skew : Nat} {judge : Judge} {w w' : Server} {t t' : Nat}
    (h : Goes C skew judge w t w' t') (gid gid' : GroupId) :
    (w.tells C gid t).clash (w'.tells C gid' t') = false ∧
      (w'.tells C gid' t').clash (w.tells C gid t) = false := by
  by_cases hg : gid = gid'
  · subst hg
    obtain ⟨rest, e⟩ := later_prefix C h gid
    have time := later_time C h
    have len : (w.state.chain gid).length ≤ (w'.state.chain gid).length := by
      rw [← e]; simp
    have same : (w.state.chain gid).length = (w'.state.chain gid).length →
        head C (w.state.chain gid) = head C (w'.state.chain gid) := by
      intro l; rw [← e] at l ⊢
      have : rest = [] := by simpa using l
      simp [this]
    simp only [Server.tells, Answer.clash, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not,
      ne_eq, Nat.not_lt]
    refine ⟨⟨⟨?_, .inr len⟩, .inl time⟩, ⟨⟨?_, .inl time⟩, .inr len⟩⟩
    · by_cases l : (w.state.chain gid).length = (w'.state.chain gid).length
      · exact .inr (same l)
      · exact .inl l
    · by_cases l : (w'.state.chain gid).length = (w.state.chain gid).length
      · exact .inr (same l.symm).symm
      · exact .inl l
  · have : gid' ≠ gid := fun e => hg e.symm
    simp [Server.tells, Answer.clash, hg, this]

/-- Two answers signed with one key that do not go together were not both given
    by a server that keeps to one history, whichever came first. A server
    started again from less than it had recorded, with the same key, is such a
    server too: the proof is about the key, whatever the reason. -/
theorem clash_is_proof {skew : Nat} {judge : Judge} {x y : Said} (clash : x.answer.clash y.answer = true) :
    ¬∃ (w w' : Server) (t t' : Nat) (gid gid' : GroupId), Goes C skew judge w t w' t' ∧
      ((w.says C gid t = x ∧ w'.says C gid' t' = y) ∨
        (w.says C gid t = y ∧ w'.says C gid' t' = x)) := by
  rintro ⟨w, w', t, t', gid, gid', h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact absurd clash (by simp [Server.says, (honest_never_clashes C h gid gid').1])
  · exact absurd clash (by simp [Server.says, (honest_never_clashes C h gid gid').2])

/-- A server signs with the one key it was started with. -/
theorem one_key {skew : Nat} {judge : Judge} {w w' : Server} {t t' : Nat}
    (h : Goes C skew judge w t w' t') (gid gid' : GroupId) :
    (w'.says C gid' t').key = (w.says C gid t).key := by
  show w'.key = w.key
  induction h with
  | refl => rfl
  | step r _ _ ih => exact (server_step_key C _ r).trans ih

/-- An action the server says it has recorded is there, at that place, in every
    history it shows from then on: one that lacks it proves that the server kept
    it back. -/
theorem recorded_is_kept {skew : Nat} {judge : Judge} {w w' : Server} {now t' : Nat}
    {a : Action} (yes : w.records C skew judge now a = true)
    (h : Goes C skew judge (w.step C skew judge (.admit now a)) now w' t') :
    w.answer C skew judge now a =
        .last a.gid ((w.state.chain a.gid).length + 1) (some (C.digest (.ixn a))) now ∧
      a ∈ w'.state.chain a.gid := by
  have took := yes
  simp only [Server.records, Bool.and_eq_true] at took
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp took.2
  obtain ⟨_, rfl⟩ := (admit_some C).mp ht
  have after : (w.step C skew judge (.admit now a)).state = w.state.append a := by
    simp [Server.step, took.1, step, ht, (arrived_state C _ _ _).1]
  constructor
  · simp [Server.answer, yes, Server.tells, after, State.append, head]
  · refine (later_prefix C h a.gid).subset ?_
    rw [after]; simp [State.append]

/-! ## A refusal can be checked -/

/-- A history of one identity is determined by its last event. -/
theorem kel_of_tip {l₁ l₂ : List Event} (h₁ : KelLine C l₁) (h₂ : KelLine C l₂)
    (h : tip C l₁ = tip C l₂) : l₁ = l₂ := by
  have inj : ∀ x y : Event, C.digest x = C.digest y → x = y := C.digest_inj
  induction h₁ generalizing l₂ with
  | nil =>
    cases h₂ with
    | nil => rfl
    | one => simp [tip] at h
    | snoc => rw [tip_append] at h; simp [tip] at h
  | one a _ ha =>
    cases h₂ with
    | nil => simp [tip] at h
    | one b _ _ => rw [inj a b (by simpa [tip] using h)]
    | snoc l x b _ _ _ hb =>
      rw [tip_append] at h
      have : a = b := inj a b (by simpa [tip] using h)
      rw [this, hb] at ha; cases ha
  | snoc l x a _ hx _ ha ih =>
    rw [tip_append] at h
    cases h₂ with
    | nil => simp [tip] at h
    | one b _ hb =>
      have : a = b := inj a b (by simpa [tip] using h)
      rw [this, hb] at ha; cases ha
    | snoc l' x' b hl' hx' _ hb =>
      rw [tip_append] at h
      have : a = b := inj a b (Option.some.inj h)
      subst this
      have prev : x = x' := inj x x' (Option.some.inj (ha.symm.trans hb))
      rw [ih hl' (by simp [tip, hx, hx', prev])]

/-- Whoever has the history a refusal names, and that of the signer, gets by the
    rules the same yes or no as the server: a refusal that does not hold is
    found out. Who may be added is the one thing that depends on the server:
    whether it has the identity of the one to add. -/
theorem refusal_checked {skew : Nat} {judge : Judge} {s s' : State} {now : Nat} {a : Action}
    (h : Reachable C skew judge s) (h' : Reachable C skew judge s')
    (same : head C (s.chain a.gid) = head C (s'.chain a.gid))
    (signer : tip C (s.kel a.signer) = tip C (s'.kel a.signer))
    (known : madeFor s a.gid = madeFor s' a.gid) :
    Admissible C skew judge now s a ↔ Admissible C skew judge now s' a := by
  have i := inv_reachable C h
  have i' := inv_reachable C h'
  have chains : s.chain a.gid = s'.chain a.gid :=
    chain_of_head C (i.chain_line _) (i'.chain_line _) same
  have kels : s.kel a.signer = s'.kel a.signer :=
    kel_of_tip C (i.kel_line _) (i'.kel_line _) signer
  unfold Admissible
  rw [chains, kels, known]

/-- What a server that follows the rules refuses, the rules refuse, or the group
    is not served by it at that time. -/
theorem refused_by_the_rules {skew : Nat} {judge : Judge} {w : Server} {now : Nat} {a : Action}
    (h : w.answer C skew judge now a =
      .refused a (head C (w.state.chain a.gid)) (tip C (w.state.kel a.signer)) now) :
    w.takes C skew a = false ∨ ¬Admissible C skew judge now w.state a := by
  by_cases yes : w.records C skew judge now a = true
  · simp [Server.answer, yes, Server.tells] at h
  · by_cases t : w.takes C skew a = true
    · refine .inr fun adm => yes ?_
      simp [Server.records, t, admit, adm]
    · exact .inl (by simpa using t)

/-! ## The key the members check answers with -/

/-- The first action of a group says which key its members accept. -/
theorem accepted_first {skew : Nat} {a : Action} {c : Config} {k : ServerKey}
    (create : a.payload = .genesis c k) :
    (group C skew [a]).place = ⟨none, k⟩ := by
  have none_open : (Group.none.ready a).proposals = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    obtain ⟨p, hp, _⟩ := (later_ready Group.none a).proposals q hq
    cases hp
  have : group C skew [a] = (Group.none.step (idOf C) skew a).group := rfl
  rw [this, step_group _ _ _ _ (by simp [Payload.isCome, create])]
  simp [direct, create, judge, none_open, enactFull, cleanup]

/-- A group is created only with the key of the server that records it, so the
    members check the server's answers from the first on. -/
theorem founded_with {skew : Nat} {judge : Judge} {w : Server} {now : Nat} {a : Action}
    {c : Config} {k : ServerKey} (create : a.payload = .genesis c k)
    (yes : w.records C skew judge now a = true) :
    k = w.key ∧ accepted C skew (w.step C skew judge (.admit now a)).state a.gid = w.key := by
  have took := yes
  simp only [Server.records, Bool.and_eq_true] at took
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp took.2
  obtain ⟨adm, rfl⟩ := (admit_some C).mp ht
  have key : k = w.key := by
    have := took.1
    unfold Server.takes at this
    cases hw : w.waits a.gid with
    | some here => simp [hw, create] at this
    | none =>
      simp only [hw, create, Bool.and_eq_true, beq_iff_eq] at this
      exact this.2
  have new : w.state.chain a.gid = [] := (adm.2.2.2.1 (by simp [create, Payload.isGenesis])).1
  refine ⟨key, ?_⟩
  have after : (w.step C skew judge (.admit now a)).state.chain a.gid = [a] := by
    simp [Server.step, took.1, step, ht, State.append, new, (arrived_state C _ _ _).1]
  rw [accepted, after, accepted_first C create, key]


theorem hush_place (g : Group) (i : Nat) (who : List Ident) : (hush g i who).1.place = g.place := by
  unfold hush; split <;> rfl

theorem lapse_place (g : Group) (i : Nat) : (lapse g i).1.place = g.place :=
  hush_place g i _

/-- A decision that takes effect changes the accepted key only to the one it
    gives. -/
theorem enact_key (g : Group) (i : Nat) (p : Proposal) :
    (enact g i p).1.place.key = g.place.key ∨ p.mutation.accepts (enact g i p).1.place.key := by
  unfold enact
  dsimp only
  split
  · simp only [lapse_place]
    cases hm : p.mutation <;> simp [Mutation.apply, cleanup, Group.see, Mutation.accepts]
  · exact .inl rfl

theorem Decides.key {due : Proposal → Prop} {g h : Group} (d : Decides due g h)
    (changed : h.place.key ≠ g.place.key) :
    ∃ g' i p, Decides due g g' ∧ p ∈ g'.proposals ∧ (passesFull g' p = true ∨ due p) ∧
      p.mutation.accepts h.place.key ∧ (enact g' i p).1.place.key = h.place.key ∧
      Decides due (enact g' i p).1 h := by
  induction d with
  | refl => exact absurd rfl changed
  | silence i who _ ih =>
    obtain ⟨g', j, p, d, rest⟩ := ih (by rwa [hush_place])
    exact ⟨g', j, p, .silence i who d, rest⟩
  | @vote g h i p hp hw d ih =>
    by_cases same : h.place.key = (enact g i p).1.place.key
    · rcases enact_key g i p with e | e
      · exact absurd (same.trans e) changed
      · exact ⟨g, i, p, .refl g, hp, hw, by rw [same]; exact e, same.symm, d⟩
    · obtain ⟨g', j, q, d', rest⟩ := ih same
      exact ⟨g', j, q, .vote i p hp hw d', rest⟩

/-- Whatever a server records, short of a coming, the key its members check it
    with changes only when a decision of this group for the new key takes effect. Either that is
    before the action, as time passes: the group goes from what was recorded to
    `g`, where a majority of all its admins approves the decision or its wait is
    over (`Fallen`), which a majority of those present had approved after every
    action since the wait began (`deadline_was_approved`). Or it is with the
    action: the group goes from what the action itself does to `g`, where a
    majority of all its admins approves. -/
theorem accepted_by_vote {skew : Nat} {l : List Action} {a : Action}
    (later : a.payload.isGenesis = false) (other : a.payload.isCome = false)
    (changed : (group C skew (l ++ [a])).place.key ≠ (group C skew l).place.key) :
    ∃ g i p, p ∈ g.proposals ∧ p.mutation.accepts (group C skew (l ++ [a])).place.key ∧
      (enact g i p).1.place.key = (group C skew (l ++ [a])).place.key ∧
      ((Decides (Fallen (group C skew l) a.time) (group C skew l) g ∧
          (passesFull g p = true ∨ Fallen (group C skew l) a.time p)) ∨
        (Decides (fun _ => False)
            (cleanup (direct (idOf C a) ((group C skew l).ready a) a)) g ∧
          passesFull g p = true)) := by
  rw [group_append] at changed ⊢
  generalize group C skew l = g at changed ⊢
  rw [step_group _ _ _ _ other] at changed ⊢
  have ready : (g.ready a).place = (advance g a.time).1.place := rfl
  have own : (direct (idOf C a) (g.ready a) a).place = (g.ready a).place := by
    unfold direct
    cases hp : a.payload <;> simp_all [Payload.isGenesis, Group.see]
  have judged := judge_decides (direct (idOf C a) (g.ready a) a) a.time
  by_cases same : (judge skew (direct (idOf C a) (g.ready a) a) a.time).1.place.key =
      (advance g a.time).1.place.key
  · obtain ⟨g', i, p, d, hp, why, ok, is, _⟩ := (advance_decides g a.time).key
      (fun e => changed (same.trans e))
    exact ⟨g', i, p, hp, by simp only [same]; exact ok, by simp only [same]; exact is, .inl ⟨d, why⟩⟩
  · obtain ⟨g', i, p, d, hp, why, ok, is, _⟩ := judged.key (fun e => same (e.trans (by
      show (direct (idOf C a) (g.ready a) a).place.key = _
      rw [own, ready])))
    exact ⟨g', i, p, hp, ok, is, .inr ⟨d, why.resolve_right id⟩⟩

end KelGroups.Sovereign
