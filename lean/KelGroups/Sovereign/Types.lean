/-
  KelGroups.Sovereign.Types — member KEL events, group actions, and the
  explicit cryptographic assumptions every definition is parameterised by.

  Digests and signatures are the scalar types of `KERI.Crypto`. The event
  shapes of `KERI.Event` are not reused: `KELEvent` has one uniform
  `priorDigest` and a `Key` signer, and `EventPayload.Ixn` anchors only a
  digest list, so neither can carry a group action's group id, payload and
  `prev`.
-/
import KERI.Crypto

namespace KelGroups.Sovereign

open KERI.Crypto

/-- A member identifier: the prefix (SAID) of a hosted KEL. -/
abbrev Ident := SAID

/-- Where a server is reached. -/
abbrev Address := Nat

/-- The public key a server signs its answers with. -/
abbrev ServerKey := Nat

/-- Where a group is: the last address its admins moved it to, none if they
    never did, and the key of the server they accept. -/
structure Site where
  address : Option Address
  key : ServerKey
  deriving DecidableEq, Repr

/-- A group identifier: the identifier of its founder. -/
abbrev GroupId := SAID

/-- How many of `n` voters an application question needs. -/
inductive ThresholdRule where
  /-- `num/den` of the voters, rounded up. -/
  | atLeast (num den : Nat)
  /-- `num/den` of the voters rounded down, plus one. -/
  | moreThan (num den : Nat)
  deriving DecidableEq, Repr

/-- The number of approvals the rule asks for among `n` voters. -/
def ThresholdRule.count : ThresholdRule → Nat → Nat
  | .atLeast num den, n => (n * num + den - 1) / den
  | .moreThan num den, n => n * num / den + 1

/-- A rule is valid when its denominator is positive and it asks for between
    1 and `n` approvals for every `n > 0`. -/
def ThresholdRule.valid : ThresholdRule → Bool
  | .atLeast num den => decide (0 < num ∧ num ≤ den)
  | .moreThan num den => decide (num < den)

/-- The parameters of a group, chosen at creation and changed by vote. Times
    are in seconds. There is no default. -/
structure Config where
  /-- A signer is present up to this long after their last recorded action. -/
  silence : Nat
  /-- How long a decision that depends on silence waits. -/
  wait : Nat
  /-- The threshold of application questions; membership always takes a
      majority. -/
  threshold : ThresholdRule
  /-- The version of the application's rules, for the members' programs. -/
  rules : Nat
  deriving DecidableEq, Repr

/-- Both periods exceed the clock skew the server allows, and the threshold is
    valid. -/
def Config.valid (skew : Nat) (c : Config) : Bool :=
  decide (skew < c.silence) && decide (skew < c.wait) && c.threshold.valid

/-- A change that has to be voted. -/
inductive Mutation where
  | remove (x : Ident)
  | grant (x : Ident)
  | revoke (x : Ident)
  | configure (c : Config)
  /-- Members make `x` an admin while no admin is present. -/
  | elect (x : Ident)
  /-- The group goes on on the server at this address, and nowhere else. That
      server signs its answers with this key. -/
  | move (to : Address) (key : ServerKey)
  /-- The server the group is on signs its answers with this key from now on. -/
  | accept (key : ServerKey)
  deriving DecidableEq, Repr

/-- Whether the change says where the group is, or with which key. -/
def Mutation.isPlace : Mutation → Bool
  | .move _ _ | .accept _ => true
  | _ => false

/-- Whether the members, not the admins, vote on the change. -/
def Mutation.isElect : Mutation → Bool
  | .elect _ => true
  | _ => false

/-- Group action payload. Opaque to the core except the membership vocabulary. -/
inductive Payload where
  /-- Create a group, on the server that signs with this key. -/
  | genesis (c : Config) (server : ServerKey)
  | add (x : Ident)
  /-- Open a proposal; its id is the digest of this action. -/
  | propose (m : Mutation)
  /-- Approve the open proposal with this id. -/
  | approve (id : Digest)
  /-- Take back the open proposal with this id: its proposer's alone to
      sign. -/
  | withdraw (id : Digest)
  | leave
  /-- Sign of presence; changes nothing else. -/
  | present
  /-- Application data, opaque to the core. -/
  | app (data : Nat)
  /-- The signer's word that the group comes to this address, with a server
      that signs with this key. No proposal and no vote: the group is there once
      more than half of all the admins have said it. -/
  | come (to : Address) (key : ServerKey)
  /-- An admin's word that the checkpoint of the action with this digest has this
      print. It changes nothing in the group. -/
  | vouch (at_ : Digest) (print : Nat)
  deriving DecidableEq, Repr

/-- Whether the payload is a coming. -/
def Payload.isCome : Payload → Bool
  | .come _ _ => true
  | _ => false

/-- Whether the payload creates a group. -/
def Payload.isGenesis : Payload → Bool
  | .genesis _ _ => true
  | _ => false

/-- A group action: an interaction event in the signer's own KEL. `p` links
    the signer's KEL, `prev` links the group chain (none at genesis). `time`
    is in seconds and is signed with the rest. -/
structure Action where
  signer : Ident
  gid : GroupId
  p : Digest
  payload : Payload
  prev : Option Digest
  time : Nat
  sig : Signature
  deriving DecidableEq, Repr

/-- Inception of a member KEL. An identity takes part in one group, and says
    which when it is made: the one it names, or the one it founds. Key material
    and next-key commitment are the opaque `body`, judged only by the abstract
    KERI validity predicate. -/
structure Inception where
  pfx : Ident
  /-- The group it is for; none for a founder's. -/
  group : Option GroupId
  /-- Digest of the introduction shown to the admin, if there was one. The
      rules never look at it. -/
  intro : Option Digest
  body : Nat
  deriving DecidableEq, Repr

/-- The only group an identity can take part in. A founder's has the
    founder's own identifier. -/
def Inception.home (e : Inception) : GroupId := e.group.getD e.pfx

/-- Rotation of a member KEL; `body` is opaque as for inception. -/
structure Rotation where
  pfx : Ident
  p : Digest
  body : Nat
  deriving DecidableEq, Repr

/-- An event of a member KEL. -/
inductive Event where
  | icp (e : Inception)
  | rot (r : Rotation)
  | ixn (a : Action)
  deriving DecidableEq, Repr

/-- The KERI `p` link of an event; inception has none. -/
def Event.p : Event → Option Digest
  | .icp _ => none
  | .rot r => some r.p
  | .ixn a => some a.p

/-- Every cryptographic assumption of the model, as data plus named
    properties. Nothing here is a Lean `axiom`; theorems take it as a
    parameter. -/
structure Assumptions where
  /-- Digest of a member KEL event. -/
  digest : Event → Digest
  /-- Signature validity of a group action. -/
  sigOk : Action → Bool
  /-- KERI validity of an inception. -/
  icpOk : Inception → Bool
  /-- KERI validity of a rotation against the KEL it extends. -/
  rotOk : List Event → Rotation → Bool
  /-- Distinct events have distinct digests. -/
  digest_inj : ∀ e e', digest e = digest e' → e = e'
  /-- No event carries its own digest as its `p`. -/
  no_self_p : ∀ e, e.p ≠ some (digest e)
  /-- No group action carries its own digest as its `prev`. -/
  no_self_prev : ∀ a : Action, a.prev ≠ some (digest (.ixn a))
  /-- An identifier is the digest of its inception: it has only one, on every
      server. -/
  icp_unique : ∀ e e', icpOk e = true → icpOk e' = true → e.pfx = e'.pfx → e = e'
  /-- So an inception cannot name the group that has its own identifier. -/
  icp_no_self : ∀ e, icpOk e = true → e.group ≠ some e.pfx

end KelGroups.Sovereign
