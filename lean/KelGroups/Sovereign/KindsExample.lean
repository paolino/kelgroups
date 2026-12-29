/-
  KelGroups.Sovereign.KindsExample — two members, two kinds of key, one
  group. The checks are toys that differ, so that a signature right for one
  kind is wrong for the other.
-/
import KelGroups.Sovereign.Kinds
import KelGroups.Sovereign.Example

namespace KelGroups.Sovereign.Kinded

open KERI.Crypto

/-- Two kinds. Nothing is said of what they are. -/
inductive Kind where
  | first
  | second
  deriving DecidableEq, Repr

def alice : Ident := 1
def bob : Ident := 2

/-- The signature each kind takes, whatever is signed. -/
def signature : Key Kind → Signature
  | ⟨.first, m⟩ => m + 1
  | ⟨.second, m⟩ => 2 * m + 7

def commit : Key Kind → Digest
  | ⟨.first, m⟩ => 1000 + m
  | ⟨.second, m⟩ => 2000 + m

def reveal (k next : Key Kind) : Reveal Kind := ⟨k, commit next, signature k⟩

/-- What the bodies hold. Alice starts with the first kind and has promised one
    of the second; Bob stays with the first. -/
def reads : Nat → Option (Reveal Kind)
  | 100 => some (reveal ⟨.first, 10⟩ ⟨.second, 11⟩)
  | 200 => some (reveal ⟨.first, 20⟩ ⟨.first, 21⟩)
  | 110 => some (reveal ⟨.second, 11⟩ ⟨.second, 12⟩)
  | 210 => some (reveal ⟨.first, 21⟩ ⟨.second, 22⟩)
  | 220 => some (reveal ⟨.second, 22⟩ ⟨.second, 23⟩)
  -- a key nobody promised
  | 111 => some (reveal ⟨.second, 99⟩ ⟨.second, 12⟩)
  -- the promised key, signed as the first kind signs
  | 112 => some ⟨⟨.second, 11⟩, commit ⟨.second, 12⟩, signature ⟨.first, 11⟩⟩
  -- a newcomer of the second kind, signed as the first kind signs
  | 300 => some ⟨⟨.second, 30⟩, commit ⟨.second, 31⟩, signature ⟨.first, 30⟩⟩
  -- the same newcomer, rightly signed
  | 400 => some (reveal ⟨.second, 40⟩ ⟨.second, 41⟩)
  | _ => none

def S : Scheme Kind where
  check k m _ sig := sig == signature ⟨k, m⟩
  reads := reads
  commit := commit

def inceptionOf (x : Ident) : Inception :=
  ⟨x, if x = alice then none else some alice, none, x * 100⟩

def base : Assumptions :=
  { concrete with
    icpOk := fun e => e == inceptionOf e.pfx
    icp_unique := fun e e' h h' same => by
      rw [beq_iff_eq.mp h, beq_iff_eq.mp h', same]
    icp_no_self := fun e h => by
      rw [beq_iff_eq.mp h]
      unfold inceptionOf
      split
      · simp
      · rename_i other
        intro same
        exact other (Option.some.inj same).symm }

def C := S.over base
def yes : Judge := fun _ _ => true
def run (s : State) (op : Op) : State := S.step base 1 yes s op

/-- An action of `x`, on the tip of their history and the head of the group,
    signed as `k` signs. -/
def by_ (s : State) (x : Ident) (k : Key Kind) (payload : Payload) : Action :=
  ⟨x, alice, (tip C (s.kel x)).getD 0, payload, head C (s.chain alice), 0, signature k⟩

def act (s : State) (x : Ident) (k : Key Kind) (payload : Payload) : State :=
  run s (.admit 0 (by_ s x k payload))

/-- Whether the server takes it. -/
def takes (s : State) (x : Ident) (k : Key Kind) (payload : Payload) : Bool :=
  (act s x k payload).chain alice != s.chain alice

def rotation (s : State) (x : Ident) (body : Nat) : Op :=
  .rotate ⟨x, (tip C (s.kel x)).getD 0, body⟩

def moves (s : State) (x : Ident) (body : Nat) : Bool :=
  (run s (rotation s x body)).kel x != s.kel x

/-! ### One group, both of the first kind -/

def hosted : State :=
  run (run State.empty (.host (inceptionOf alice))) (.host (inceptionOf bob))

def founded : State :=
  act hosted alice ⟨.first, 10⟩ (.genesis ⟨3, 2, .atLeast 1 2, 1⟩ 100)

def together : State :=
  act (act founded alice ⟨.first, 10⟩ (.add bob)) bob ⟨.first, 20⟩ .present

#guard (together.chain alice).length == 3
#guard S.keyOf (together.kel alice) == some ⟨.first, 10⟩
-- A first key signed as the other kind signs is not taken.
#guard (run together (.host (inceptionOf 3))).kel 3 == []
#guard (run together (.host (inceptionOf 4))).kel 4 != []

/-! ### Alice moves to the second kind -/

-- Neither a key she did not promise, nor the promised one checked as the other
-- kind, is taken.
#guard !moves together alice 111
#guard !moves together alice 112
#guard moves together alice 110

def mixed : State := run together (rotation together alice 110)

#guard S.keyOf (mixed.kel alice) == some ⟨.second, 11⟩
#guard S.keyOf (mixed.kel bob) == some ⟨.first, 20⟩
-- The group is what it was.
#guard mixed.chain alice == together.chain alice
#guard (group C 1 (mixed.chain alice)).admins == [alice]
#guard (group C 1 (mixed.chain alice)).members == [bob, alice]
-- What she signed before, with a key of the other kind, still checks.
#guard S.verified (mixed.kel alice)

/-! ### Side by side -/

-- Her old key signs nothing more; her new one does.
#guard !takes mixed alice ⟨.first, 10⟩ .present
#guard takes mixed alice ⟨.second, 11⟩ .present
-- Bob has not changed and is not stopped.
#guard takes mixed bob ⟨.first, 20⟩ .present
#guard takes mixed bob ⟨.first, 20⟩ (.app 7)

/-! ### Bob changes key within the first kind, then keeps going -/

def later : State :=
  run (act (act mixed alice ⟨.second, 11⟩ .present) bob ⟨.first, 20⟩ .present)
    (rotation (act (act mixed alice ⟨.second, 11⟩ .present) bob ⟨.first, 20⟩ .present)
      bob 210)

#guard S.keyOf (later.kel bob) == some ⟨.first, 21⟩
#guard takes later bob ⟨.first, 21⟩ .present
#guard !takes later bob ⟨.first, 20⟩ .present
#guard S.verified (later.kel alice) && S.verified (later.kel bob)
#guard (later.chain alice).length == 5

end KelGroups.Sovereign.Kinded
