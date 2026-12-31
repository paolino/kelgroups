/-
  KelGroups.Sovereign.Place — a group is on one server, and its admins can move
  it to another.

  A move is voted like every change the admins vote. The group remembers the
  last address it was moved to, and each server remembers which one that was
  when the group was founded or started there. As long as the two agree the
  server serves the group; from the moment they differ it records nothing more,
  neither of the group nor of its members, and names the new address.

  A copy of a group is what was recorded of it, in the order it was recorded.
  A server that is given one performs every operation of it by the same rules,
  so a started group is a group like any other.
-/
import KelGroups.Sovereign.Replay

namespace KelGroups.Sovereign

open KERI.Crypto

/-- A server: its state and, per group, the address its admins had last moved
    it to when it was founded or started here. -/
structure Server where
  state : State
  since : GroupId → Option Address
  /-- What it signs its answers with. -/
  key : ServerKey
  /-- Per group, the address this server is reached at while it waits for the
      admins to say the group comes to it. -/
  waits : GroupId → Option Address
  /-- Per group the server waits for: whether the group had left this server
      when it was given the copy. -/
  left : GroupId → Bool

def Server.empty (key : ServerKey) : Server :=
  ⟨State.empty, fun _ => none, key, fun _ => none, fun _ => false⟩

variable (C : Assumptions)

/-- The last address the recorded history of a group moves it to. -/
def place (skew : Nat) (s : State) (gid : GroupId) : Option Address :=
  (group C skew (s.chain gid)).place.address

/-- The key of the server the group accepts, as its recorded history says. -/
def accepted (skew : Nat) (s : State) (gid : GroupId) : ServerKey :=
  (group C skew (s.chain gid)).place.key

/-- Whether the server serves the group: it is not waiting for it, and no move
    was recorded since it came. -/
def Server.serves (skew : Nat) (w : Server) (gid : GroupId) : Bool :=
  w.waits gid == none && place C skew w.state gid == w.since gid

/-- Whether this group already has signatures to come here: the server waits for
    it and has recorded that an admin says it comes. From then on no other copy
    of the group is taken. -/
def Server.signedFor (skew : Nat) (w : Server) (gid : GroupId) : Bool :=
  match w.waits gid with
  | some here => (group C skew (w.state.chain gid)).coming.any (·.2 == ⟨some here, w.key⟩)
  | none => false

/-- Whether the group left this server and has not arrived again: the server
    holds a history of the group that it neither serves nor waits for, or it
    waits again for a group that had left it. -/
def Server.departed (skew : Nat) (w : Server) (gid : GroupId) : Bool :=
  !(w.state.chain gid).isEmpty &&
    (match w.waits gid with
      | none => !w.serves C skew gid
      | some _ => w.left gid)

/-- Where the server says a group that left it went: where the history it holds
    puts the group. It goes on saying so while it waits for the group again. -/
def Server.wentTo (skew : Nat) (w : Server) (gid : GroupId) : Option Address :=
  if w.departed C skew gid then place C skew w.state gid else none

/-- Whether the server takes an action. When a move that was waiting has come
    to its instant by the time of the action, only a bare sign of presence is
    taken, for the move to be recorded. A group is created only with the key
    this server has. -/
def Server.takes (skew : Nat) (w : Server) (a : Action) : Bool :=
  match w.waits a.gid with
  -- waiting: only that the group comes here, to this address and this key
  | some here => a.payload == .come here w.key
  | none =>
    w.serves C skew a.gid && !a.payload.isCome &&
      ((advance (group C skew (w.state.chain a.gid)) a.time).1.place.address == w.since a.gid ||
        a.payload == .present) &&
      (match a.payload with
        | .genesis _ k => k == w.key
        | _ => true)

/-- Whether the server serves the only group an identity can take part in, or
    waits for it: a member may have to change their key before they can say
    that the group comes here. -/
def Server.servesOwner (skew : Nat) (w : Server) (x : Ident) : Bool :=
  match home (w.state.kel x) with
  | some gid => w.serves C skew gid || w.waits gid != none
  | none => false

/-! ## Copies -/

/-- An operation of a copy of `gid`: hosting and rotations of identities made
    for it, and its actions, each at its own time. -/
def Op.concerns (s : State) (gid : GroupId) : Op → Bool
  | .host e => e.home == gid
  | .rotate r => home (s.kel r.pfx) == some gid
  | .admit now a => a.gid == gid && now == a.time

/-- Whether the state holds what the operation records. -/
def Op.held (s : State) : Op → Bool
  | .host e => (s.kel e.pfx).contains (.icp e)
  | .rotate r => (s.kel r.pfx).contains (.rot r)
  | .admit _ a => (s.chain a.gid).contains a

/-- An operation that must be accepted. -/
def perform (skew : Nat) (judge : Judge) (s : State) : Op → Option State
  | .host e => host C s e
  | .rotate r => rotate C s r
  | .admit now a => admit C skew judge now s a

/-- Perform a copy of `gid`, but for what is already here; none as soon as an
    operation is refused or concerns another group. -/
def perform_copy (skew : Nat) (judge : Judge) (gid : GroupId) :
    List Op → State → Option State
  | [], s => some s
  | op :: ops, s =>
    if !op.concerns s gid then none
    else if op.held s then perform_copy skew judge gid ops s
    else (perform C skew judge s op).bind (perform_copy skew judge gid ops)

/-- The state without the identities made for `gid`. -/
def State.without (s : State) (gid : GroupId) : State :=
  { s with kel := fun i => if home (s.kel i) == some gid then [] else s.kel i }

/-- Whether a copy lists an event of an identity. An interaction is listed as the
    action it carries. -/
def listed (copy : List Op) : Event → Bool
  | .icp e => copy.any fun
    | .host e' => e' == e
    | _ => false
  | .rot r => copy.any fun
    | .rotate r' => r' == r
    | _ => false
  | .ixn a => copy.any fun
    | .admit _ a' => a' == a
    | _ => false

/-- Whether the copy has every action the server has recorded of the group. The
    identities' own histories are not asked of it: as at any waiting server,
    what is here of them is joined with what comes, and a copy that parts from
    it is not performed. -/
def Server.covered (w : Server) (gid : GroupId) (copy : List Op) : Bool :=
  (w.state.chain gid).all (fun a => listed copy (.ixn a))

/-- Give a server a copy of a group, at the address it is reached at. Refused
    while the group is served here, and once signatures to come here are
    recorded. A server that the group has left takes only a copy that has
    every action it recorded of the group. Before any signature a server that waits
    can be given a longer copy. Where
    the recorded history ends up at this
    address and accepts this server's key, the server serves it at once: the
    admins had moved it here. Otherwise it waits for the admins of that history
    to say that the group comes. Identities made for a group that was never here
    are taken
    from the copy alone, so that nobody hosted beforehand can stop it. -/
def Server.start (skew : Nat) (judge : Judge) (w : Server) (now : Nat) (here : Address)
    (gid : GroupId) (copy : List Op) : Option Server :=
  let absent := (w.state.chain gid).isEmpty
  if (!absent && w.serves C skew gid) || w.signedFor C skew gid ||
      (w.departed C skew gid && !w.covered gid copy) then none
  else
    (perform_copy C skew judge gid copy (if absent then w.state.without gid else w.state)).bind
      fun t =>
        if !(t.chain gid).isEmpty && decide ((group C skew (t.chain gid)).last ≤ now) then
          some ⟨t, upd w.since gid (some here), w.key,
            upd w.waits gid
              (if (group C skew (t.chain gid)).place == ⟨some here, w.key⟩ then none
               else some here),
            upd w.left gid (w.departed C skew gid)⟩
        else none

/-- Give actions back to a server that serves the group and has lost them: put
    back from an older file, it holds fewer than were signed. Only a copy with
    every action the server holds is taken, so nothing recorded here goes; what
    comes is performed as any other. Whoever runs the server does it. -/
def Server.regain (skew : Nat) (judge : Judge) (w : Server) (now : Nat)
    (gid : GroupId) (copy : List Op) : Option Server :=
  if !(w.state.chain gid).isEmpty && w.serves C skew gid && w.covered gid copy then
    (perform_copy C skew judge gid copy w.state).bind fun t =>
      if (group C skew (t.chain gid)).last ≤ now then some { w with state := t } else none
  else none

/-- Start a group over from a history its admins are to choose, on a server that
    holds nothing of it: whoever runs the server has put away what was there.
    Wherever that history puts the group, here too, the server only waits: its
    admins say that it comes, or it is not served. -/
def Server.startOver (skew : Nat) (judge : Judge) (w : Server) (now : Nat)
    (here : Address) (gid : GroupId) (copy : List Op) : Option Server :=
  if (w.state.chain gid).isEmpty then
    (perform_copy C skew judge gid copy (w.state.without gid)).bind fun t =>
      if !(t.chain gid).isEmpty && decide ((group C skew (t.chain gid)).last ≤ now) then
        some ⟨t, upd w.since gid (some here), w.key, upd w.waits gid (some here),
          upd w.left gid false⟩
      else none
  else none

/-- What can be asked of a server. -/
inductive Request where
  | host (e : Inception)
  | rotate (r : Rotation)
  | admit (now : Nat) (a : Action)
  | start (now : Nat) (here : Address) (gid : GroupId) (copy : List Op)
  | regain (now : Nat) (gid : GroupId) (copy : List Op)
  | startOver (now : Nat) (here : Address) (gid : GroupId) (copy : List Op)

/-- What a server does once an action of `gid` is recorded: a group it was
    waiting for, and that is now at this address with this key, is served from
    here on. Where the group was here already, as after a start over, it is once
    no signature waits for others. -/
def Server.arrived (skew : Nat) (w : Server) (gid : GroupId) : Server :=
  match w.waits gid with
  | some here =>
    if (group C skew (w.state.chain gid)).place == ⟨some here, w.key⟩ &&
        (group C skew (w.state.chain gid)).coming.isEmpty then
      { w with waits := upd w.waits gid none }
    else w
  | none => w

/-- One step of a server; what is refused changes nothing. -/
def Server.step (skew : Nat) (judge : Judge) (w : Server) : Request → Server
  | .host e => { w with state := KelGroups.Sovereign.step C skew judge w.state (.host e) }
  | .rotate r =>
    if w.servesOwner C skew r.pfx then
      { w with state := KelGroups.Sovereign.step C skew judge w.state (.rotate r) }
    else w
  | .admit now a =>
    if w.takes C skew a then
      Server.arrived C skew
        { w with state := KelGroups.Sovereign.step C skew judge w.state (.admit now a) } a.gid
    else w
  | .start now here gid copy =>
    (w.start C skew judge now here gid copy).getD w
  | .regain now gid copy => (w.regain C skew judge now gid copy).getD w
  | .startOver now here gid copy => (w.startOver C skew judge now here gid copy).getD w

/-- The servers reachable from an empty one. -/
inductive Lives (skew : Nat) (judge : Judge) : Server → Prop
  | empty (key : ServerKey) : Lives skew judge (Server.empty key)
  | step {w : Server} (r : Request) : Lives skew judge w → Lives skew judge (w.step C skew judge r)

/-! ## A started group is a group like any other -/

theorem perform_step {skew : Nat} {judge : Judge} {s t : State} {op : Op}
    (h : perform C skew judge s op = some t) : step C skew judge s op = t := by
  cases op <;> simp only [perform] at h <;> simp [step, h]

theorem perform_copy_steps {skew : Nat} {judge : Judge} {gid : GroupId} :
    ∀ (ops : List Op) (s t : State), perform_copy C skew judge gid ops s = some t →
      Steps C skew judge s t := by
  intro ops
  induction ops with
  | nil => intro s t h; simp [perform_copy] at h; exact h ▸ .refl s
  | cons op ops ih =>
    intro s t h
    unfold perform_copy at h
    split at h
    · cases h
    · split at h
      · exact ih s t h
      · obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
        have one : Steps C skew judge s u := by
          have := Steps.tail (C := C) (skew := skew) (judge := judge) op (.refl s)
          rwa [perform_step C hu] at this
        exact steps_trans C one (ih u t ht)

theorem home_append {l : List Event} {e : Event} (h : l ≠ []) : home (l ++ [e]) = home l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => cases x <;> rfl

theorem without_kel {s : State} {gid : GroupId} {i : Ident} (h : home (s.kel i) ≠ some gid) :
    (s.without gid).kel i = s.kel i := by
  simp [State.without, h]

theorem madeFor_without {s : State} {gid g : GroupId} (h : g ≠ gid) :
    madeFor (s.without gid) g = madeFor s g := by
  funext x
  unfold madeFor
  by_cases hx : home (s.kel x) = some gid
  · have : gid ≠ g := fun e => h e.symm
    have gone : (s.without gid).kel x = [] := by simp [State.without, hx]
    rw [gone, hx]
    simp [home, this]
  · rw [without_kel hx]

/-- Leaving out the identities made for a group that is not here leaves a state
    the server could have reached without them. -/
theorem without_reachable {skew : Nat} {judge : Judge} {s : State} {gid : GroupId}
    (h : Reachable C skew judge s) (none_here : s.chain gid = []) :
    Reachable C skew judge (s.without gid) := by
  unfold Reachable at h
  induction h with
  | refl =>
    have : State.empty.without gid = State.empty := by
      simp [State.without, State.empty]
    rw [this]; exact .refl _
  | @tail t op ht ih =>
    have before : t.chain gid = [] := by
      have := (step_prefix C skew judge t op).2 gid
      rw [none_here] at this
      exact List.prefix_nil.mp this
    have base := ih before
    cases op with
    | host e =>
      simp only [step]
      cases hh : host C t e with
      | none => exact base
      | some t' =>
        obtain ⟨he, rfl⟩ := host_some C hh
        have ok : C.icpOk e = true := by
          unfold host at hh; split at hh
          · rename_i hc; simp at hc; exact hc.2
          · cases hh
        simp only [Option.getD_some]
        by_cases hg : e.home = gid
        · have : State.without { t with kel := upd t.kel e.pfx [.icp e] } gid = t.without gid := by
            simp only [State.without, State.mk.injEq, and_true]
            funext i
            by_cases hi : i = e.pfx
            · subst hi; simp [home, hg, he]
            · simp [upd_other _ _ hi]
          rw [this]; exact base
        · have : State.without { t with kel := upd t.kel e.pfx [.icp e] } gid =
              step C skew judge (t.without gid) (.host e) := by
            have empty : (t.without gid).kel e.pfx = [] := by simp [State.without, he]
            have done : step C skew judge (t.without gid) (.host e) =
                { t.without gid with kel := upd (t.without gid).kel e.pfx [.icp e] } := by
              simp [step, host, empty, ok]
            rw [done]
            simp only [State.without, State.mk.injEq, and_true]
            funext i
            by_cases hi : i = e.pfx
            · subst hi; simp [home, hg]
            · simp [upd_other _ _ hi]
          rw [this]; exact .tail _ base
    | rotate r =>
      simp only [step]
      cases hh : rotate C t r with
      | none => exact base
      | some t' =>
        have hr := hh
        obtain ⟨tipped, rfl⟩ := rotate_some C hh
        have ne : t.kel r.pfx ≠ [] := by
          intro e; rw [e] at tipped; simp [tip] at tipped
        simp only [Option.getD_some]
        by_cases hg : home (t.kel r.pfx) = some gid
        · have : State.without
              { t with kel := upd t.kel r.pfx (t.kel r.pfx ++ [.rot r]) } gid = t.without gid := by
            simp only [State.without, State.mk.injEq, and_true]
            funext i
            by_cases hi : i = r.pfx
            · subst hi; simp [home_append ne, hg]
            · simp [upd_other _ _ hi]
          rw [this]; exact base
        · have : State.without
              { t with kel := upd t.kel r.pfx (t.kel r.pfx ++ [.rot r]) } gid =
              step C skew judge (t.without gid) (.rotate r) := by
            have ok : (C.rotOk (t.kel r.pfx) r && tip C (t.kel r.pfx) == some r.p) = true := by
              unfold rotate at hr; split at hr
              · assumption
              · cases hr
            have done : step C skew judge (t.without gid) (.rotate r) =
                { t.without gid with
                  kel := upd (t.without gid).kel r.pfx (t.kel r.pfx ++ [.rot r]) } := by
              simp only [step, rotate, without_kel hg, ok, if_true, Option.getD_some]
            rw [done]
            simp only [State.without, State.mk.injEq, and_true]
            funext i
            by_cases hi : i = r.pfx
            · subst hi; simp [home_append ne, hg]
            · simp [upd_other _ _ hi]
          rw [this]; exact .tail _ base
    | admit now a =>
      have after := none_here
      simp only [step] at after ⊢
      cases hh : admit C skew judge now t a with
      | none => exact base
      | some t' =>
        rw [hh] at after
        obtain ⟨adm, rfl⟩ := (admit_some C).mp hh
        simp only [Option.getD_some] at after ⊢
        have hg : a.gid ≠ gid := by
          intro e; rw [← e] at after; simp [State.append] at after
        have inv := inv_admit C (inv_reachable C ht) adm
        have signer : home (t.kel a.signer) = some a.gid := by
          have ne : t.kel a.signer ≠ [] := by
            intro e; have := adm.2.1; rw [e] at this; simp [tip] at this
          have := inv.signers a.gid a (by simp [State.append])
          simpa [State.append, home_append ne] using this
        have other : home (t.kel a.signer) ≠ some gid := by
          rw [signer]; intro e; exact hg (Option.some.inj e)
        have adm' : Admissible C skew judge now (t.without gid) a := by
          refine ⟨adm.1, ?_, adm.2.2.1, ?_, ?_⟩
          · rw [without_kel other]; exact adm.2.1
          · rw [without_kel other]; exact adm.2.2.2.1
          · rw [madeFor_without hg]; exact adm.2.2.2.2
        have : (t.append a).without gid = step C skew judge (t.without gid) (.admit now a) := by
          simp only [step, (admit_some C).mpr ⟨adm', rfl⟩, Option.getD_some]
          simp only [State.append, without_kel other]
          simp only [State.without, State.mk.injEq, and_true]
          funext i
          have ne : t.kel a.signer ≠ [] := by
            intro e; have := adm.2.1; rw [e] at this; simp [tip] at this
          by_cases hi : i = a.signer
          · subst hi; simp [home_append ne, other]
          · simp [upd_other _ _ hi]
        rw [this]; exact .tail _ base

/-- An action's signer is in the group it acts in. -/
theorem signer_home {skew : Nat} {judge : Judge} {now : Nat} {s : State} {a : Action}
    (hi : Inv C skew s) (adm : Admissible C skew judge now s a) :
    home (s.kel a.signer) = some a.gid := by
  have ne : s.kel a.signer ≠ [] := by
    intro e; have := adm.2.1; rw [e] at this; simp [tip] at this
  have := (inv_admit C hi adm).signers a.gid a (by simp [State.append])
  simpa [State.append, home_append ne] using this

/-- Performing a copy of one group changes no other group and no identity made
    for another. -/
theorem perform_copy_only {skew : Nat} {judge : Judge} {gid g : GroupId} (hg : g ≠ gid) :
    ∀ (ops : List Op) (s t : State), Inv C skew s →
      perform_copy C skew judge gid ops s = some t →
      t.chain g = s.chain g ∧ ∀ x, home (s.kel x) = some g → t.kel x = s.kel x := by
  intro ops
  induction ops with
  | nil => intro s t _ h; simp [perform_copy] at h; subst h; exact ⟨rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    intro s t hi h
    unfold perform_copy at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · exact ih s t hi h
      · obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
        have hiu : Inv C skew u := by
          rw [← perform_step C hu]; exact inv_step C hi op
        obtain ⟨later_chain, later_kel⟩ := ih u t hiu ht
        have one : u.chain g = s.chain g ∧ ∀ x, home (s.kel x) = some g → u.kel x = s.kel x := by
          cases op with
          | host e =>
            obtain ⟨he, rfl⟩ := host_some C hu
            refine ⟨rfl, fun x hx => ?_⟩
            have : x ≠ e.pfx := by intro e'; rw [e', he] at hx; cases hx
            simp [upd_other _ _ this]
          | rotate r =>
            obtain ⟨_, rfl⟩ := rotate_some C hu
            refine ⟨rfl, fun x hx => ?_⟩
            have : x ≠ r.pfx := by
              intro e'; subst e'
              simp [Op.concerns, hx, hg] at hc
            simp [upd_other _ _ this]
          | admit now a =>
            obtain ⟨adm, rfl⟩ := (admit_some C).mp hu
            have ha : a.gid = gid := by simp [Op.concerns] at hc; exact hc.1
            refine ⟨by simp [State.append, ha, upd_other _ _ hg], fun x hx => ?_⟩
            have : x ≠ a.signer := by
              intro e'; subst e'
              rw [signer_home C hi adm, ha] at hx
              exact hg (Option.some.inj hx).symm
            simp [State.append, upd_other _ _ this]
        exact ⟨later_chain.trans one.1, fun x hx =>
          (later_kel x (by rw [one.2 x hx]; exact hx)).trans (one.2 x hx)⟩

/-- What a start did. -/
theorem start_some {skew : Nat} {judge : Judge} {w w' : Server} {now : Nat} {here : Address}
    {gid : GroupId} {copy : List Op}
    (h : w.start C skew judge now here gid copy = some w') :
    (w.state.chain gid = [] ∨ w.serves C skew gid = false) ∧
    perform_copy C skew judge gid copy
      (if w.state.chain gid = [] then w.state.without gid else w.state) = some w'.state ∧
    w'.state.chain gid ≠ [] ∧ (group C skew (w'.state.chain gid)).last ≤ now ∧
    w'.since = upd w.since gid (some here) ∧ w'.key = w.key ∧
    w'.waits = upd w.waits gid
      (if (group C skew (w'.state.chain gid)).place == ⟨some here, w.key⟩ then none
       else some here) ∧
    w.signedFor C skew gid = false ∧
    w'.left = upd w.left gid (w.departed C skew gid) ∧
    (w.departed C skew gid = true → w.covered gid copy = true) := by
  unfold Server.start at h
  simp only at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp h
    split at hs
    · rename_i hok
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hok
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hc
      refine ⟨?_, ?_, hok.1, hok.2, rfl, rfl, rfl, hc.1.2, rfl, fun gone => ?_⟩
      · by_cases e : w.state.chain gid = []
        · exact .inl e
        · refine .inr ?_
          simpa [e] using hc.1.1
      · simpa [List.isEmpty_iff] using ht
      · simpa [gone] using hc.2
    · cases hs

/-- What giving actions back did. -/
theorem regain_some {skew : Nat} {judge : Judge} {w w' : Server} {now : Nat}
    {gid : GroupId} {copy : List Op}
    (h : w.regain C skew judge now gid copy = some w') :
    w.serves C skew gid = true ∧ w.covered gid copy = true ∧
    perform_copy C skew judge gid copy w.state = some w'.state ∧
    (group C skew (w'.state.chain gid)).last ≤ now ∧
    w' = { w with state := w'.state } := by
  unfold Server.regain at h
  split at h
  · rename_i hc
    obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp h
    split at hs
    · rename_i hl
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.2, hc.2, ht, hl, rfl⟩
    · cases hs
  · cases h

/-- A server gives nothing up for what it is given back, and takes nothing of a
    group it does not serve. -/
theorem regain_unserved {skew : Nat} {judge : Judge} {w : Server} {now : Nat}
    {gid : GroupId} {copy : List Op} (away : w.serves C skew gid = false) :
    w.regain C skew judge now gid copy = none := by
  simp [Server.regain, away]

/-- What a start over did. -/
theorem startOver_some {skew : Nat} {judge : Judge} {w w' : Server} {now : Nat}
    {here : Address} {gid : GroupId} {copy : List Op}
    (h : w.startOver C skew judge now here gid copy = some w') :
    w.state.chain gid = [] ∧
    perform_copy C skew judge gid copy (w.state.without gid) = some w'.state ∧
    w'.state.chain gid ≠ [] ∧ (group C skew (w'.state.chain gid)).last ≤ now ∧
    w'.since = upd w.since gid (some here) ∧ w'.key = w.key ∧
    w'.waits = upd w.waits gid (some here) ∧ w'.left = upd w.left gid false := by
  unfold Server.startOver at h
  split at h
  · rename_i empty
    obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp h
    split at hs
    · rename_i hok
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hok
      exact ⟨List.isEmpty_iff.mp empty, ht, hok.1, hok.2, rfl, rfl, rfl, rfl⟩
    · cases hs
  · cases h

/-- A start over leaves every other group as it was. -/
theorem startOver_other {skew : Nat} {judge : Judge} {w w' : Server} {now : Nat}
    {here : Address} {gid other : GroupId} {copy : List Op}
    (reach : Reachable C skew judge w.state) (ne : gid ≠ other)
    (h : w.startOver C skew judge now here other copy = some w') :
    w'.state.chain gid = w.state.chain gid ∧
      (∀ x, home (w.state.kel x) = some gid → w'.state.kel x = w.state.kel x) ∧
      w'.since gid = w.since gid ∧ w'.waits gid = w.waits gid ∧
      w'.left gid = w.left gid := by
  obtain ⟨empty, ht, _, _, since, _, waits, left⟩ := startOver_some C h
  have only := perform_copy_only C ne _ _ _
    (inv_reachable C (without_reachable C reach empty)) ht
  refine ⟨only.1, fun x hx => ?_, ?_, ?_, ?_⟩
  · have hx' : home (w.state.kel x) ≠ some other := by
      rw [hx]; intro e; exact ne (Option.some.inj e)
    rw [only.2 x (by rw [without_kel hx']; exact hx), without_kel hx']
  · rw [since, upd_other _ _ ne]
  · rw [waits, upd_other _ _ ne]
  · rw [left, upd_other _ _ ne]

/-- A server that holds something of a group does not start it over. -/
theorem startOver_held {skew : Nat} {judge : Judge} {w : Server} {now : Nat}
    {here : Address} {gid : GroupId} {copy : List Op}
    (held : w.state.chain gid ≠ []) :
    w.startOver C skew judge now here gid copy = none := by
  simp [Server.startOver, held]

/-- What a server does when something is recorded changes only what it waits
    for. -/
theorem arrived_state (skew : Nat) (w : Server) (gid : GroupId) :
    (Server.arrived C skew w gid).state = w.state ∧
    (Server.arrived C skew w gid).since = w.since ∧
    (Server.arrived C skew w gid).key = w.key := by
  unfold Server.arrived
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- Recording something of one group ends the wait for no other. -/
theorem arrived_waits (skew : Nat) (w : Server) {gid g : GroupId} (h : gid ≠ g) :
    (Server.arrived C skew w g).waits gid = w.waits gid := by
  unfold Server.arrived
  split
  · split
    · simp [upd_other _ _ h]
    · rfl
  · rfl

/-- Every state a server gets to, copies included, is one the empty server
    reaches by recording: whatever holds of those holds after a move. -/
theorem lives_reachable {skew : Nat} {judge : Judge} {w : Server} (h : Lives C skew judge w) :
    Reachable C skew judge w.state := by
  induction h with
  | empty _ => exact .refl _
  | @step w r _ ih =>
    cases r with
    | host e => exact Steps.tail (.host e) ih
    | rotate r =>
      simp only [Server.step]; split
      · exact Steps.tail (.rotate r) ih
      · exact ih
    | admit now a =>
      simp only [Server.step]; split
      · rw [(arrived_state C _ _ _).1]; exact Steps.tail (.admit now a) ih
      · exact ih
    | start now here gid copy =>
      simp only [Server.step]
      cases hs : w.start C skew judge now here gid copy with
      | none => exact ih
      | some w' =>
        obtain ⟨_, ht, _⟩ := start_some C hs
        refine steps_trans C ?_ (perform_copy_steps C _ _ _ ht)
        split
        · rename_i e; exact without_reachable C ih e
        · exact ih
    | regain now gid copy =>
      simp only [Server.step]
      cases hs : w.regain C skew judge now gid copy with
      | none => exact ih
      | some w' =>
        exact steps_trans C ih (perform_copy_steps C _ _ _ (regain_some C hs).2.2.1)
    | startOver now here gid copy =>
      simp only [Server.step]
      cases hs : w.startOver C skew judge now here gid copy with
      | none => exact ih
      | some w' =>
        obtain ⟨empty, ht, _⟩ := startOver_some C hs
        exact steps_trans C (without_reachable C ih empty) (perform_copy_steps C _ _ _ ht)

/-! ## After a move -/

/-- Once a move is recorded the server records nothing more of the group, nor of
    the identities made for it, until it is given a copy of it again. -/
theorem nothing_after_move {skew : Nat} {judge : Judge} {w : Server}
    (hw : Lives C skew judge w) {gid : GroupId} (moved : w.serves C skew gid = false)
    (not_waiting : w.waits gid = none)
    (r : Request) (not_started : ∀ now here copy, r ≠ .start now here gid copy)
    (not_over : ∀ now here copy, r ≠ .startOver now here gid copy) :
    (w.step C skew judge r).state.chain gid = w.state.chain gid ∧
    (∀ x, home (w.state.kel x) = some gid →
      (w.step C skew judge r).state.kel x = w.state.kel x) ∧
    (w.step C skew judge r).serves C skew gid = false := by
  have inv := inv_reachable C (lives_reachable C hw)
  have done : ∀ w' : Server, w'.state.chain gid = w.state.chain gid →
      w'.since gid = w.since gid → w'.waits gid = w.waits gid →
      w'.serves C skew gid = false := by
    intro w' hc hs hz
    simpa [Server.serves, place, hc, hs, hz] using moved
  cases r with
  | host e =>
    simp only [Server.step, step]
    cases hh : host C w.state e with
    | none => exact ⟨rfl, fun _ _ => rfl, moved⟩
    | some t =>
      obtain ⟨he, rfl⟩ := host_some C hh
      refine ⟨rfl, fun x hx => ?_, done _ rfl rfl rfl⟩
      have : x ≠ e.pfx := by intro e'; rw [e', he] at hx; cases hx
      simp [upd_other _ _ this]
  | rotate r =>
    simp only [Server.step]
    split
    · rename_i ho
      simp only [step]
      cases hh : rotate C w.state r with
      | none => exact ⟨rfl, fun _ _ => rfl, moved⟩
      | some t =>
        obtain ⟨_, rfl⟩ := rotate_some C hh
        refine ⟨rfl, fun x hx => ?_, done _ rfl rfl rfl⟩
        have : x ≠ r.pfx := by
          intro e'; subst e'
          simp [Server.servesOwner, hx, moved, not_waiting] at ho
        simp [upd_other _ _ this]
    · exact ⟨rfl, fun _ _ => rfl, moved⟩
  | admit now a =>
    simp only [Server.step]
    split
    · rename_i ht
      have hg : gid ≠ a.gid := by
        intro e; subst e; simp [Server.takes, not_waiting, moved] at ht
      rw [(arrived_state C _ _ _).1]
      simp only [step]
      cases hh : admit C skew judge now w.state a with
      | none =>
        refine ⟨rfl, fun _ _ => rfl, done _ ?_ ?_ ?_⟩
        · rw [(arrived_state C _ _ _).1]; rfl
        · rw [(arrived_state C _ _ _).2.1]
        · rw [arrived_waits C _ _ hg]
      | some t =>
        obtain ⟨adm, rfl⟩ := (admit_some C).mp hh
        have hc : (w.state.append a).chain gid = w.state.chain gid := by
          simp [State.append, upd_other _ _ hg]
        refine ⟨hc, fun x hx => ?_, done _ ?_ ?_ ?_⟩
        · have signer := signer_home C inv adm
          have : x ≠ a.signer := by
            intro e; subst e; rw [signer] at hx; exact hg (Option.some.inj hx).symm
          simp [State.append, upd_other _ _ this]
        · rw [(arrived_state C _ _ _).1]; exact hc
        · rw [(arrived_state C _ _ _).2.1]
        · rw [arrived_waits C _ _ hg]
    · exact ⟨rfl, fun _ _ => rfl, moved⟩
  | start now here g copy =>
    have hg : g ≠ gid := by
      rintro rfl; exact not_started now here copy rfl
    simp only [Server.step]
    cases hs : w.start C skew judge now here g copy with
    | none => exact ⟨rfl, fun _ _ => rfl, moved⟩
    | some w' =>
      obtain ⟨_, ht, _, _, since, _, waits, _⟩ := start_some C hs
      have other : gid ≠ g := fun e => hg e.symm
      have keep : w'.state.chain gid = w.state.chain gid ∧
          ∀ x, home (w.state.kel x) = some gid → w'.state.kel x = w.state.kel x := by
        split at ht
        · rename_i e
          have from' := inv_reachable C (without_reachable C (lives_reachable C hw) e)
          have only := perform_copy_only C other _ _ _ from' ht
          refine ⟨only.1, fun x hx => ?_⟩
          have hx' : home (w.state.kel x) ≠ some g := by
            rw [hx]; intro e'; exact other (Option.some.inj e')
          have := only.2 x (by rw [without_kel hx']; exact hx)
          rw [this, without_kel hx']
        · exact perform_copy_only C other _ _ _ inv ht
      refine ⟨keep.1, keep.2, done _ keep.1 ?_ ?_⟩
      · rw [Option.getD_some, since, upd_other _ _ other]
      · rw [Option.getD_some, waits, upd_other _ _ other]
  | regain now g copy =>
    simp only [Server.step]
    cases hs : w.regain C skew judge now g copy with
    | none => exact ⟨rfl, fun _ _ => rfl, moved⟩
    | some w' =>
      obtain ⟨served, _, ht, _, shape⟩ := regain_some C hs
      have other : gid ≠ g := by
        rintro rfl; rw [moved] at served; cases served
      have keep := perform_copy_only C other _ _ _ inv ht
      exact ⟨keep.1, keep.2, done _ keep.1 (by rw [Option.getD_some, shape]) (by rw [Option.getD_some, shape])⟩
  | startOver now here g copy =>
    have other : gid ≠ g := by
      rintro rfl; exact not_over now here copy rfl
    simp only [Server.step]
    cases hs : w.startOver C skew judge now here g copy with
    | none => exact ⟨rfl, fun _ _ => rfl, moved⟩
    | some w' =>
      obtain ⟨c, k, s, z, _⟩ := startOver_other C (lives_reachable C hw) other hs
      exact ⟨c, k, done _ c s z⟩

/-- When a move that was waiting has come to its instant, the server takes only
    a bare sign of presence, by which it is recorded. -/
theorem only_presence_when_due {skew : Nat} {w : Server} {a : Action}
    (not_waiting : w.waits a.gid = none)
    (due : (advance (group C skew (w.state.chain a.gid)) a.time).1.place.address ≠ w.since a.gid)
    (h : w.takes C skew a = true) : a.payload = .present := by
  simp only [Server.takes, not_waiting, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1.2.resolve_left due

/-! ## The new server -/

/-- A copy given to a server is taken whole: whatever was recorded here before is
    kept. -/
theorem started {skew : Nat} {judge : Judge} {w w' : Server} {now : Nat} {here : Address}
    {gid : GroupId} {copy : List Op}
    (h : w.start C skew judge now here gid copy = some w') :
    w.state.chain gid <+: w'.state.chain gid := by
  obtain ⟨_, ht, _⟩ := start_some C h
  have := (steps_prefix C (perform_copy_steps C _ _ _ ht)).2 gid
  split at this
  · rename_i e; rw [e]; exact List.nil_prefix
  · exact this

/-- In a line everything but the last element is linked to. -/
theorem Line.followed {α : Type} {link : α → Option Digest} {d : α → Digest}
    {first later : α → Prop} {l : List α} (h : Line link d first later l) :
    ∀ x ∈ l, l.getLast? = some x ∨ ∃ y ∈ l, link y = some (d x) := by
  induction h with
  | nil => simp
  | one a _ _ => intro x hx; simp at hx; subst hx; exact .inl rfl
  | snoc l a b _ hlast _ hb ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · refine .inr ?_
      rcases ih x hx with e | ⟨y, hy, hy'⟩
      · rw [hlast] at e
        exact ⟨b, by simp, by rw [hb, Option.some.inj e]⟩
      · exact ⟨y, List.mem_append_left _ hy, hy'⟩
    · simp at hx; subst hx; exact .inl (by simp)

/-- Two histories of the same actions are the same history. -/
theorem chain_of_actions {l₁ l₂ : List Action} (h₁ : ChainLine C l₁) (h₂ : ChainLine C l₂)
    (same : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  refine chain_of_head C h₁ h₂ ?_
  have inj : ∀ x y : Action, C.digest (.ixn x) = C.digest (.ixn y) → x = y :=
    chain_digest_inj C
  cases e₁ : l₁.getLast? with
  | none =>
    have : l₁ = [] := List.getLast?_eq_none_iff.mp e₁
    subst this
    have : l₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      have := (same a).mpr ha; simp at this
    rw [this]
  | some z =>
    have hz := (same z).mp (List.mem_of_getLast? e₁)
    rcases h₂.followed z hz with e₂ | ⟨y, hy, linked⟩
    · simp [head, e₁, e₂]
    · exact absurd linked ((h₁.props inj).2.2 z e₁ y ((same y).mpr hy))

/-- After a copy the actions here are those that were here and those of the
    copy, no more and no less. -/
theorem perform_copy_actions {skew : Nat} {judge : Judge} {gid : GroupId} :
    ∀ (ops : List Op) (s t : State), perform_copy C skew judge gid ops s = some t →
      ∀ a, a ∈ t.chain gid ↔ (a ∈ s.chain gid ∨ ∃ now, Op.admit now a ∈ ops) := by
  intro ops
  induction ops with
  | nil => intro s t h a; simp [perform_copy] at h; subst h; simp
  | cons op ops ih =>
    intro s t h a
    unfold perform_copy at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · rename_i held
        rw [ih s t h a]
        constructor
        · rintro (h | ⟨now, h⟩)
          · exact .inl h
          · exact .inr ⟨now, List.mem_cons_of_mem _ h⟩
        · rintro (h | ⟨now, h⟩)
          · exact .inl h
          · rcases List.mem_cons.mp h with e | h
            · subst e
              have ha : a.gid = gid := by simp [Op.concerns] at hc; exact hc.1
              simp only [Op.held, List.contains_iff_mem, ha] at held
              exact .inl held
            · exact .inr ⟨now, h⟩
      · obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp h
        rw [ih u t ht a]
        have one : a ∈ u.chain gid ↔ (a ∈ s.chain gid ∨ ∃ now, Op.admit now a = op) := by
          cases op with
          | host e => obtain ⟨_, rfl⟩ := host_some C hu; simp
          | rotate r => obtain ⟨_, rfl⟩ := rotate_some C hu; simp
          | admit now b =>
            obtain ⟨_, rfl⟩ := (admit_some C).mp hu
            have hb : b.gid = gid := by simp [Op.concerns] at hc; exact hc.1
            simp [State.append, hb]
        rw [one]
        constructor
        · rintro ((h | ⟨now, h⟩) | ⟨now, h⟩)
          · exact .inl h
          · exact .inr ⟨now, h ▸ List.mem_cons_self⟩
          · exact .inr ⟨now, List.mem_cons_of_mem _ h⟩
        · rintro (h | ⟨now, h⟩)
          · exact .inl (.inl h)
          · rcases List.mem_cons.mp h with e | h
            · exact .inl (.inr ⟨now, e⟩)
            · exact .inr ⟨now, h⟩

/-- A copy that has all that was recorded of a group on another server, and
    nothing else, starts the very same group: the whole history, and with it
    the members, admins, open proposals, approvals, deadlines and times, whether
    the group was never here or an earlier part of its history was. -/
theorem nothing_lost {skew : Nat} {judge : Judge} {src w w' : Server} {now : Nat}
    {here : Address} {gid : GroupId} {copy : List Op}
    (hsrc : Lives C skew judge src) (hw : Lives C skew judge w)
    (whole : ∀ a, a ∈ src.state.chain gid ↔ ∃ at_, Op.admit at_ a ∈ copy)
    (earlier : ∀ a ∈ w.state.chain gid, a ∈ src.state.chain gid)
    (h : w.start C skew judge now here gid copy = some w') :
    w'.state.chain gid = src.state.chain gid ∧
      group C skew (w'.state.chain gid) = group C skew (src.state.chain gid) := by
  have hw' : Lives C skew judge w' := by
    have := Lives.step (C := C) (.start now here gid copy) hw
    simpa [Server.step, h] using this
  obtain ⟨_, ht, _⟩ := start_some C h
  have same : w'.state.chain gid = src.state.chain gid := by
    refine chain_of_actions C ((inv_reachable C (lives_reachable C hw')).chain_line gid)
      ((inv_reachable C (lives_reachable C hsrc)).chain_line gid) fun a => ?_
    rw [perform_copy_actions C _ _ _ ht a, whole a]
    constructor
    · rintro (h | h)
      · refine (whole a).mp (earlier a ?_)
        split at h
        · exact h
        · exact h
      · exact h
    · exact .inr
  exact ⟨same, by rw [same]⟩

/-- It is the same group: two servers, or a server and a client, whose histories
    of it have the same head have the same members, admins, open proposals,
    approvals, deadlines, times and settings, whatever was moved or started. -/
theorem same_after_move {skew : Nat} {judge : Judge} {w w' : Server}
    (hw : Lives C skew judge w) (hw' : Lives C skew judge w') {gid : GroupId}
    (same : head C (w.state.chain gid) = head C (w'.state.chain gid)) :
    group C skew (w.state.chain gid) = group C skew (w'.state.chain gid) :=
  one_answer C (lives_reachable C hw) (lives_reachable C hw') same

/-- A history that a server is still serving is not served at an address its
    admins did not move it to. -/
theorem no_quiet_second {skew : Nat} {judge : Judge} {w v v' : Server}
    (hw : Lives C skew judge w) (hv : Lives C skew judge v) {gid : GroupId}
    (served : w.serves C skew gid = true) {there : Address}
    (elsewhere : w.since gid ≠ some there) {now : Nat} {copy : List Op}
    (h : v.start C skew judge now there gid copy = some v')
    (same : head C (v'.state.chain gid) = head C (w.state.chain gid)) :
    v'.serves C skew gid = false := by
  have hv' : Lives C skew judge v' := by
    have := Lives.step (C := C) (.start now there gid copy) hv
    simpa [Server.step, h] using this
  obtain ⟨_, _, _, _, since, _, _, _⟩ := start_some C h
  have : place C skew v'.state gid = place C skew w.state gid := by
    unfold place; rw [same_after_move C hv' hw same]
  simp only [Server.serves, Bool.and_eq_true, beq_iff_eq] at served
  refine Bool.eq_false_iff.mpr fun yes => elsewhere ?_
  simp only [Server.serves, Bool.and_eq_true, beq_iff_eq, since, upd_same] at yes
  rw [← served.2, ← this, yes.2]

end KelGroups.Sovereign
