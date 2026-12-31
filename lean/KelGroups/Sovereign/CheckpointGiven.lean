/-
  KelGroups.Sovereign.CheckpointGiven — a group given to a server that has none
  of its history: a checkpoint, and what was asked since.

  The server performs what came since by the rules it has for everybody, and
  takes the group only if among those actions more admins vouch for the
  checkpoint than do not. Then what it has is what a server with all the history
  has (`given_is_the_group`).
-/
import KelGroups.Sovereign.CheckpointCut

namespace KelGroups.Sovereign

open KERI.Crypto

section
variable {C : Assumptions} {judge : Judge} {K : Keys C} {J : Judged judge}

/-- What an action vouches for. -/
def Payload.vouches : Payload → Option (Digest × Nat)
  | .vouch d n => some (d, n)
  | _ => none

/-- Whether an operation is about this group, asked of a checkpoint. -/
def Brief.concerns (b : Brief K J) (gid : GroupId) : Op → Bool
  | .host e => e.home == gid
  | .rotate r => b.madeFor gid r.pfx
  | .admit now a => a.gid == gid && now == a.time

/-- Perform what came since a checkpoint, and gather who vouches for what: none
    as soon as something is refused or concerns another group. -/
def Brief.hear (skew : Nat) (gid : GroupId) :
    List Op → Brief K J → List Vouch → Option (Brief K J × List Vouch)
  | [], b, ws => some (b, ws)
  | op :: ops, b, ws =>
    if b.concerns gid op then
      (b.perform skew op).bind fun b' =>
        hear skew gid ops b' (match op with
          | .admit _ a => ⟨a.signer, a.payload.vouches, (b'.group gid).admins⟩ :: ws
          | _ => ws)
    else none

/-- Give a server a checkpoint and what came since. -/
def Brief.given (print : Brief K J → Nat) (skew : Nat) (gid : GroupId) (handed : Brief K J)
    (ops : List Op) : Option (Brief K J) :=
  (handed.point gid).bind fun p =>
    (handed.hear skew gid ops []).bind fun r =>
      if enoughEver (p.head, print handed) r.2 then some r.1 else none

/-- A print that is right at an action: that of the checkpoint cut there, in some
    history the rules allow. By `one_checkpoint` there is only one. -/
def Right (K : Keys C) (J : Judged judge) (print : Brief K J → Nat) (skew : Nat) (gid : GroupId)
    (c : Digest × Nat) : Prop :=
  ∃ s, Reachable C skew judge s ∧ Cut s gid ∧ head C (s.chain gid) = some c.1 ∧
    c.2 = print ((s.brief K J skew).only gid)

theorem hear_words {skew : Nat} {gid : GroupId} :
    ∀ {ops : List Op} {b b' : Brief K J} {ws ws' : List Vouch},
      b.hear skew gid ops ws = some (b', ws') → ∀ w ∈ ws', w ∈ ws ∨
        ∃ now a, Op.admit now a ∈ ops ∧ w.signer = a.signer ∧ w.says = a.payload.vouches := by
  intro ops
  induction ops with
  | nil => intro b b' ws ws' h w hw; cases h; exact .inl hw
  | cons op ops ih =>
    intro b b' ws ws' h w hw
    unfold Brief.hear at h
    split at h
    · obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.mp h
      rcases ih h w hw with h' | ⟨now, a, ha, r⟩
      · cases op with
        | admit now a =>
          rcases List.mem_cons.mp h' with rfl | h'
          · exact .inr ⟨now, a, List.mem_cons_self .., rfl, rfl⟩
          · exact .inl h'
        | _ => exact .inl h'
      · exact .inr ⟨now, a, List.mem_cons_of_mem _ ha, r⟩
    · cases h

/-- What a server makes of the actions since is what the history makes of them. -/
theorem hear_same {skew : Nat} {gid : GroupId} :
    ∀ {ops : List Op} {s : State} {b' : Brief K J} {ws ws' : List Vouch},
      Reachable C skew judge s →
      ((s.brief K J skew).only gid).hear skew gid ops ws = some (b', ws') →
      ∃ t, Steps C skew judge s t ∧ t = ops.foldl (step C skew judge) s ∧
        b' = (t.brief K J skew).only gid := by
  intro ops
  induction ops with
  | nil => intro s b' ws ws' _ h; cases h; exact ⟨s, .refl s, rfl, rfl⟩
  | cons op ops ih =>
    intro s b' ws ws' hr h
    unfold Brief.hear at h
    split at h
    · rename_i hc
      obtain ⟨b₁, hb, h⟩ := Option.bind_eq_some_iff.mp h
      have hc' : op.concerns s gid = true := by
        cases op with
        | host e => exact hc
        | rotate r =>
          simp only [Brief.concerns, only_madeFor, brief_madeFor] at hc; exact hc
        | admit now a => exact hc
      rw [only_the_same K J hr hc', same_as_with_the_history] at hb
      simp only [Option.map_map, Option.map_eq_some_iff] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      have hs := perform_step C hu
      obtain ⟨t, h1, h2, h3⟩ := ih (s := u) (hs ▸ hr.tail op) h
      have one : Steps C skew judge s u := hs ▸ .tail op (.refl s)
      exact ⟨t, steps_trans C one h1, by rw [h2, List.foldl_cons, hs], h3⟩
    · cases h

/-- What a server ends up with is a real history of the group, seen from its
    checkpoint. -/
def Real (K : Keys C) (J : Judged judge) (skew : Nat) (gid : GroupId) (handed b : Brief K J)
    (ops : List Op) : Prop :=
  ∃ s t, Reachable C skew judge s ∧ Cut s gid ∧ handed = (s.brief K J skew).only gid ∧
    Steps C skew judge s t ∧ t = ops.foldl (step C skew judge) s ∧
    b = (t.brief K J skew).only gid

/-- An honest admin vouches only for what they made from the history. -/
def HonestFor (K : Keys C) (J : Judged judge) (print : Brief K J → Nat) (skew : Nat)
    (gid : GroupId) (ops : List Op) (x : Ident) : Prop :=
  ∀ now a, Op.admit now a ∈ ops → a.signer = x →
    ∀ c, a.payload.vouches = some c → Right K J print skew gid c

/-- Whoever knows one honest admin among those who vouched needs nothing else: a
    newcomer, the admin who let them in. -/
theorem one_you_trust {print : Brief K J → Nat} {skew : Nat} {gid : GroupId}
    {handed b : Brief K J} {ops : List Op} {ws : List Vouch} {p : Point J} {x : Ident}
    (hh : handed.hear skew gid ops [] = some (b, ws))
    -- nobody finds another with the same print
    (apart : ∀ s, Reachable C skew judge s →
      print handed = print ((s.brief K J skew).only gid) → handed = (s.brief K J skew).only gid)
    (hx : x ∈ vouched (p.head, print handed) ws) (honest : HonestFor K J print skew gid ops x) :
    Real K J skew gid handed b ops := by
  obtain ⟨v, hv, hs, hc, _⟩ := vouched_wrote hx
  rcases hear_words hh v hv with hv | ⟨now, a, ha, e1, e2⟩
  · cases hv
  · obtain ⟨s, hr, cut, _, hpr⟩ := honest now a ha (e1.symm.trans hs) _ (e2.symm.trans hc)
    have same := apart s hr hpr
    rw [same] at hh
    obtain ⟨t, h1, h2, h3⟩ := hear_same hr hh
    exact ⟨s, t, hr, cut, same, h1, h2, h3⟩

/-- A server that was given a checkpoint and what came since has the group as it
    is, if whenever enough had signed at most half of those who could would sign
    for what is false. Who the admins are the checkpoint itself says: somebody who
    makes a group up makes up its admins too, and against that there is only a
    signer one knows (`one_you_trust`). -/
theorem given_is_the_group {print : Brief K J → Nat} {skew : Nat} {gid : GroupId}
    {handed b : Brief K J} {ops : List Op} {false_ : Ident → Bool}
    (h : handed.given print skew gid ops = some b)
    (apart : ∀ s, Reachable C skew judge s →
      print handed = print ((s.brief K J skew).only gid) → handed = (s.brief K J skew).only gid)
    (honest : ∀ x, false_ x = false → HonestFor K J print skew gid ops x)
    (half : ∀ p b' ws, handed.point gid = some p → handed.hear skew gid ops [] = some (b', ws) →
      ∀ later w past, ws = later ++ w :: past →
        enoughNow (p.head, print handed) (w :: past) = true →
        2 * ((couldSign (p.head, print handed) w past).filter false_).length ≤
          (couldSign (p.head, print handed) w past).length) :
    Real K J skew gid handed b ops := by
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b₁, ws⟩, hh, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i he
    cases h
    obtain ⟨later, w, past, hw, hn⟩ := enough_at he
    simp only at hw
    obtain ⟨x, hx, hf⟩ := an_honest_one hn (half p b₁ ws hp hh later w past hw hn)
    have up : ∀ l : List Vouch, x ∈ vouched (p.head, print handed) (l ++ w :: past) := by
      intro l
      induction l with
      | nil => exact hx
      | cons v l ih =>
        simp only [List.cons_append, vouched]
        split
        · exact List.mem_cons_of_mem _ ih
        · exact ih
    exact one_you_trust hh apart (hw ▸ up later) (honest x hf)
  · cases h

end

end KelGroups.Sovereign
