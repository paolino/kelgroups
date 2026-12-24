/-
  KelGroups.Sovereign.Admission — server state, hosting, rotation, admission
  of group actions, and the states reachable from the empty server.
-/
import KelGroups.Sovereign.Membership

namespace KelGroups.Sovereign

open KERI.Crypto

/-- Server state: hosted member KELs (oldest event first) and, per group id,
    the admitted chain in admission order. An empty KEL is an unhosted
    identifier; an empty chain is an absent group. -/
structure State where
  kel : Ident → List Event
  chain : GroupId → List Action

/-- The server before anything is hosted. -/
def State.empty : State := ⟨fun _ => [], fun _ => []⟩


section
variable (C : Assumptions)

/-- Tip of a KEL: digest of its last event; none when unhosted. -/
def tip (kel : List Event) : Option Digest :=
  kel.getLast?.map C.digest

/-- Head of a group: digest of its latest admitted action; none when absent. -/
def head (chain : List Action) : Option Digest :=
  chain.getLast?.map (fun a => C.digest (.ixn a))

/-- The only group a KEL's owner can take part in, as its inception says;
    none when unhosted. -/
def home : List Event → Option GroupId
  | .icp e :: _ => some e.home
  | _ => none

/-- Whether an identifier's KEL is hosted and made for this group. -/
def madeFor (s : State) (gid : GroupId) (x : Ident) : Bool :=
  home (s.kel x) == some gid

/-- Host a new KEL from a KERI-valid inception of an unhosted identifier. -/
def host (s : State) (e : Inception) : Option State :=
  if (s.kel e.pfx).isEmpty && C.icpOk e then
    some { s with kel := upd s.kel e.pfx [.icp e] }
  else none

/-- Append a KERI-valid rotation whose `p` is the KEL tip. No group changes. -/
def rotate (s : State) (r : Rotation) : Option State :=
  if C.rotOk (s.kel r.pfx) r && tip C (s.kel r.pfx) == some r.p then
    some { s with kel := upd s.kel r.pfx (s.kel r.pfx ++ [.rot r]) }
  else none

/-- The id of a proposal: the digest of the action that opened it. -/
def idOf (a : Action) : Digest := C.digest (.ixn a)

/-- The group of a chain under these assumptions. -/
def group (skew : Nat) (chain : List Action) : Group := replay (idOf C) skew chain

/-- The members and admins of a chain. -/
def roster (skew : Nat) (chain : List Action) : Roster := (group C skew chain).roster

/-- The admission conditions: signature valid; `p` is the signer's KEL tip;
    `prev` is the group head; a genesis opens an absent group whose id is its
    signer's identifier, which was made to found it; and the group rules (`groupOk`) hold, against the server's clock
    `now`, the clock skew it allows and the application's judge. -/
def Admissible (skew : Nat) (judge : Judge) (now : Nat) (s : State) (a : Action) : Prop :=
  C.sigOk a = true ∧
  tip C (s.kel a.signer) = some a.p ∧
  head C (s.chain a.gid) = a.prev ∧
  (a.payload.isGenesis = true → 
    s.chain a.gid = [] ∧ a.gid = a.signer ∧ home (s.kel a.signer) = some a.gid) ∧
  groupOk skew (madeFor s a.gid) judge now (s.chain a.gid) (group C skew (s.chain a.gid)) a = true

instance (skew : Nat) (judge : Judge) (now : Nat) (s : State) (a : Action) :
    Decidable (Admissible C skew judge now s a) := by
  unfold Admissible; infer_instance

/-- The state after admitting `a`: appended to its signer's KEL and to its
    group's chain, in one step. -/
def State.append (s : State) (a : Action) : State :=
  { kel := upd s.kel a.signer (s.kel a.signer ++ [.ixn a])
    chain := upd s.chain a.gid (s.chain a.gid ++ [a]) }

/-- Admission: the extended state, or none (refused, nothing stored). -/
def admit (skew : Nat) (judge : Judge) (now : Nat) (s : State) (a : Action) : Option State :=
  if Admissible C skew judge now s a then some (s.append a) else none

/-- An operation submitted to the server. -/
inductive Op where
  | host (e : Inception)
  | rotate (r : Rotation)
  /-- `now` is what the server's clock says when `a` arrives. -/
  | admit (now : Nat) (a : Action)

/-- One server step; a refused operation leaves the state unchanged. -/
def step (skew : Nat) (judge : Judge) (s : State) : Op → State
  | .host e => (host C s e).getD s
  | .rotate r => (rotate C s r).getD s
  | .admit now a => (admit C skew judge now s a).getD s

/-- `Steps skew judge s t`: t follows from s by zero or more server steps. -/
inductive Steps (skew : Nat) (judge : Judge) : State → State → Prop
  | refl (s : State) : Steps skew judge s s
  | tail {s t : State} (op : Op) : Steps skew judge s t → Steps skew judge s (step C skew judge t op)

/-- States reachable from the empty server. -/
def Reachable (skew : Nat) (judge : Judge) (s : State) : Prop := Steps C skew judge State.empty s

end

end KelGroups.Sovereign
