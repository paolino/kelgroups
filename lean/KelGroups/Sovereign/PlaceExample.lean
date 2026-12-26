/-
  KelGroups.Sovereign.PlaceExample — a group moves: recorded, closed, started
  elsewhere, and what is refused on the way.
-/
import KelGroups.Sovereign.Place
import KelGroups.Sovereign.Example

namespace KelGroups.Sovereign.Moving

open KERI.Crypto
open Trace (alice bob icpA icpB)

deriving instance Hashable for ThresholdRule, Config, Mutation, Payload, Inception, Rotation, Action, Event

/-- The digests of `concrete` more than double with every event. The histories
    below are longer than those of `Trace`, so where they are evaluated, and
    only there, a digest is a hash. -/
def hashed (e : Event) : Digest := (hash e).toNat
@[implemented_by hashed]
def digest (e : Event) : Digest := concrete.digest e
def C : Assumptions := { concrete with digest := digest }

def tipOf (s : State) (i : Ident) : Digest := (tip C (s.kel i)).getD 0
def headOf (s : State) (g : GroupId) : Option Digest := head C (s.chain g)
def yes : Judge := fun _ _ => true

/-- The address of the new server, and another one. -/
def there : Address := 7
def elsewhere : Address := 8

def ask (w : Server) (r : Request) : Server := w.step C 1 yes r
/-- What a member signs, on what the server has. -/
def signs (w : Server) (t : Nat) (x : Ident) (pl : Payload) : Action :=
  ⟨x, alice, tipOf w.state x, pl, if pl.isGenesis then none else headOf w.state alice, t, x⟩
def does (w : Server) (t : Nat) (x : Ident) (pl : Payload) : Server :=
  ask w (.admit t (signs w t x pl))
def recorded (w : Server) : Nat := (w.state.chain alice).length
/-- Whether the action is recorded. -/
def takes (w : Server) (t : Nat) (x : Ident) (pl : Payload) : Bool :=
  recorded (does w t x pl) == recorded w + 1
/-- The id of the proposal opened by the last action. -/
def opened (w : Server) : Digest := (headOf w.state alice).getD 0
def serves (w : Server) : Bool := w.serves C 1 alice

/-! ### Decided by all: at once -/

def hosted : Server := ask (ask (.empty 100) (.host icpA)) (.host icpB)
def founded : Server := does hosted 0 alice (.genesis ⟨3, 2, .atLeast 1 2, 1⟩ 100)
def two : Server := does founded 0 alice (.add bob)
def asked : Server := does two 1 alice (.propose (.move there 200))
def moved : Server := does asked 1 alice (.approve (opened asked))

#guard serves asked && takes asked 1 bob (.app 7)
#guard recorded moved == 4 && !serves moved
#guard place C 1 moved.state alice == some there
-- Nothing more here: no data, no presence, no new key.
#guard !takes moved 2 bob (.app 7)
#guard !takes moved 2 bob .present
#guard tipOf (ask moved (.rotate ⟨bob, tipOf moved.state bob, 21⟩)).state bob
  == tipOf moved.state bob
#guard tipOf (ask asked (.rotate ⟨bob, tipOf asked.state bob, 21⟩)).state bob
  != tipOf asked.state bob

/-- What was recorded, in order. -/
def ops (w : Server) : List Op :=
  [.host icpA, .host icpB] ++ (w.state.chain alice).map fun a => .admit a.time a

def startAt (w : Server) (here : Address) (copy : List Op) (recover : Bool) : Option Server :=
  w.start C 1 yes 9 here alice copy recover

def arrived : Option Server := startAt (.empty 200) there (ops moved) false

#guard (arrived.map fun w => (serves w, headOf w.state alice == headOf moved.state alice))
  == some (true, true)
-- The same group: Bob goes on there.
#guard arrived.any fun w => takes w 9 bob (.app 7)
-- Only at the address the admins chose, unless it is a recovery.
#guard (startAt (.empty 300) elsewhere (ops moved) false).isNone
#guard (startAt (.empty 300) elsewhere (ops moved) true).isSome
-- Nor on a server with another key than the one the admins accepted with it.
#guard (startAt (.empty 201) there (ops moved) false).isNone
#guard (startAt (.empty 201) there (ops moved) true).map
  (fun w => (accepted C 1 w.state alice, w.key)) == some (200, 201)
-- Before the vote there is nothing to continue.
#guard (startAt (.empty 200) there (ops asked) false).isNone
-- An action missing, a member's history missing, the wrong order, another payload.
#guard (startAt (.empty 200) there ((ops moved).eraseIdx 4) true).isNone
#guard (startAt (.empty 200) there ((ops moved).eraseIdx 1) true).isNone
#guard (startAt (.empty 200) there (ops moved).reverse true).isNone
#guard (startAt (.empty 200) there ((ops asked) ++
  [.admit 1 { signs asked 1 alice (.approve (opened asked)) with payload := .leave }]) true).isNone
-- A copy that ends earlier is a valid history: nothing in it says that it is old.
#guard (startAt (.empty 200) there (ops two) true).isSome
-- Not over a group that is here, nor a second time.
#guard (startAt two there (ops moved) true).isNone
#guard arrived.any fun w => (startAt w there (ops moved) true).isNone
-- Somebody who hosted Bob's identity there first, with another key, stops nobody.
#guard (startAt (ask (ask (.empty 200) (.host icpB)) (.rotate ⟨bob, tipOf hosted.state bob, 21⟩))
  there (ops moved) false).isSome

/-! ### The key of the server -/

-- A group is created only with the key of the server it is on.
#guard recorded (does hosted 0 alice (.genesis ⟨3, 2, .atLeast 1 2, 1⟩ 101)) == 0
#guard accepted C 1 founded.state alice == 100
-- A new key counts once the admins have accepted it, and the group stays here.
def rekeyed : Server :=
  let w := does two 1 alice (.propose (.accept 101))
  does w 1 alice (.approve (opened w))
#guard accepted C 1 rekeyed.state alice == 101 && serves rekeyed
#guard takes rekeyed 1 bob (.app 7)
-- Not the one it has, and a member who is no admin cannot propose it.
#guard !takes founded 0 alice (.propose (.accept 100))
#guard !takes two 1 bob (.propose (.accept 101))
#guard moved.key == 100 && accepted C 1 moved.state alice == 200

/-! ### Back again -/

def back : Option Server := do
  let w ← arrived
  let w := does w 9 alice (.propose (.move elsewhere 100))
  let w := does w 9 alice (.approve (opened w))
  startAt moved elsewhere (ops w) false

-- The first server, reached at another address by now, goes on from what it had.
#guard back.map (fun w => (recorded w, serves w)) == some (6, true)

/-! ### Decided while somebody is silent: after the wait -/

def pair : Server :=
  let w := does two 0 alice (.propose (.grant bob))
  does w 0 alice (.approve (opened w))
/-- Bob has been silent since 0; Alice decides alone at 5, for the 8. -/
def waiting : Server :=
  let w := does pair 5 alice (.propose (.move there 200))
  does w 5 alice (.approve (opened w))

#guard (group C 1 (pair.state.chain alice)).admins == [bob, alice]
#guard recorded waiting == 6 && serves waiting
-- Before the instant all goes on, and Bob's presence stops the move.
#guard takes waiting 7 alice (.app 7)
#guard (group C 1 ((does waiting 7 bob .present).state.chain alice)).proposals.all (·.due == none)
-- From the instant on, only a bare presence, once.
#guard !takes waiting 8 alice (.app 7)
#guard takes waiting 8 bob .present
#guard !serves (does waiting 8 bob .present)
#guard !takes (does waiting 8 bob .present) 8 alice .present
-- Waiting is not enough for the other server.
#guard (startAt (.empty 200) there (ops waiting) false).isNone
#guard (startAt (.empty 200) there (ops (does waiting 8 alice .present)) false).isSome

end KelGroups.Sovereign.Moving
