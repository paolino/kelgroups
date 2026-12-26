/-
  KelGroups.Sovereign.FlyExample — a group leaves a server that does not help,
  and the three cases where what one would like to hold does not.
-/
import KelGroups.Sovereign.Fly
import KelGroups.Sovereign.PlaceExample

namespace KelGroups.Sovereign.Flying

open KERI.Crypto
open Trace (alice bob icpA icpB)
open Moving (C yes there elsewhere ask does recorded takes opened serves signs tipOf)

def elena : Ident := 5
def franco : Ident := 6
def gina : Ident := 7
def joins (x : Ident) : Inception := ⟨x, some alice, none, x * 10⟩
def icps : List Inception := [icpA, icpB, joins elena, joins franco, joins gina]

/-- What was recorded, in order, with the five identities. -/
def copy (w : Server) : List Op :=
  icps.map .host ++ (w.state.chain alice).map fun a => .admit a.time a

/-- Give the copy to a server reached at `there`. -/
def gives (w : Server) (now : Nat) (c : List Op) : Server :=
  ask w (.start now there alice c)

def comes (w : Server) (t : Nat) (x : Ident) : Server := does w t x (.come there 200)
def placeOf (w : Server) : Option Address := place C 1 w.state alice
def admins (w : Server) : List Ident := (group C 1 (w.state.chain alice)).admins

/-- Silent after 3, decisions wait 2; the server's key is 100. -/
def founded : Server :=
  let w := icps.foldl (fun w e => ask w (.host e)) (.empty 100)
  does w 0 alice (.genesis ⟨3, 2, .atLeast 1 2, 1⟩ 100)

/-- Add a member and make them an admin, the given admins saying yes. -/
def makes (w : Server) (x : Ident) (who : List Ident) : Server :=
  let w := does w 0 alice (.add x)
  let w := does w 0 alice (.propose (.grant x))
  let id := opened w
  who.foldl (fun w y => does w 0 y (.approve id)) w

def pairOfAdmins : Server := makes founded bob [alice]

/-! ### The server stops answering: two admins leave it -/

def waiting : Server := gives (.empty 200) 9 (copy pairOfAdmins)

#guard admins pairOfAdmins == [bob, alice]
#guard !serves waiting && recorded waiting == recorded pairOfAdmins
-- Nothing is recorded but that the group comes here.
#guard !takes waiting 9 alice (.app 7)
#guard !takes waiting 9 alice .present
#guard !takes waiting 9 alice (.come elsewhere 200)
#guard !takes waiting 9 alice (.come there 100)
#guard takes waiting 9 alice (.come there 200)
-- One of two is not enough, and saying it twice changes nothing.
#guard !serves (comes waiting 9 alice)
#guard !takes (comes waiting 9 alice) 9 alice (.come there 200)
-- Both: the group is here and goes on.
def flown : Server := comes (comes waiting 9 alice) 9 bob
#guard serves flown && placeOf flown == some there
#guard takes flown 9 bob (.app 7)
-- A member who signed after the copy changes their key and can then say it.
#guard tipOf (ask waiting (.rotate ⟨bob, tipOf waiting.state bob, 21⟩)).state bob
  != tipOf waiting.state bob

/-! ### A move passed by those present and a coming may share no admin

Five admins; three are silent. Alice proposes a move and Bob says yes: among
the two present that is enough, after the wait. The three others, from the copy
that ends before the proposal, take the group somewhere else. Neither set of
signatures contains an admin of the other. -/

def five : Server :=
  let w := makes pairOfAdmins elena [bob]
  let w := makes w franco [bob, elena]
  makes w gina [bob, elena]

def quiet : Server := does (does five 5 alice .present) 5 bob .present
def proposed : Server := does quiet 5 alice (.propose (.move elsewhere 100))
def approved : Server := does proposed 5 bob (.approve (opened proposed))
def gone : Server := does approved 8 alice .present

#guard admins five == [gina, franco, elena, bob, alice]
#guard placeOf gone == some elsewhere && !serves gone
def otherPlace : Server :=
  comes (comes (comes (gives (.empty 200) 9 (copy quiet)) 9 elena) 9 franco) 9 gina
#guard placeOf otherPlace == some there && serves otherPlace

/-! ### Admins removed while silent can still take the group from an old copy

Three admins; Bob and Elena are silent and Alice removes them both, alone,
after the wait. From the copy that ends before, Bob and Elena are still two
admins of three. They signed nothing since, so no two actions of theirs follow
the same one. -/

def three : Server := makes pairOfAdmins elena [bob]
def alone : Server := does three 5 alice .present
def removes (w : Server) (t : Nat) (x : Ident) : Server :=
  let w := does w t alice (.propose (.revoke x))
  let w := does w t alice (.approve (opened w))
  does w (t + 3) alice .present

def removed : Server := removes (removes alone 5 bob) 8 elena

#guard admins removed == [alice]
def takenBack : Server :=
  comes (comes (gives (.empty 200) 12 (copy three)) 12 bob) 12 elena
#guard serves takenBack && admins takenBack == [elena, bob, alice]
-- The history with the removals is longer, and another one.
#guard removed.state.chain alice != takenBack.state.chain alice
-- They part after the seven actions of the copy.
#guard (takenBack.state.chain alice).take 7 == (removed.state.chain alice).take 7
#guard (takenBack.state.chain alice).take 8 != (removed.state.chain alice).take 8

/-! ### What arriving does, and what it does not

Three admins, two silent. Alice alone proposes to end Bob's role and says yes:
it takes effect after the wait. A copy is taken before that, and given to
another server long after. -/

def pending : Server :=
  let w := does alone 5 alice (.propose (.revoke bob))
  does w 5 alice (.approve (opened w))

def groupOf (w : Server) := group C 1 (w.state.chain alice)
def late : Server := gives (.empty 200) 12 (copy pending)
def landedThere : Server := comes (comes late 12 bob) 12 elena

#guard (groupOf pending).proposals.map (·.due.isSome) == [true]
#guard (groupOf pending).presentAdmins == [alice]
-- One of three is short of half: it brings nothing, and nobody is heard by it.
#guard !serves (comes late 12 bob)
#guard (groupOf (comes late 12 bob)).presentAdmins == [alice]
-- Two: the group is here and everybody counts as heard, Alice included.
#guard serves landedThere
#guard (groupOf landedThere).presentAdmins == [elena, bob, alice]
-- What was waiting is still open, has no deadline, and did not fall due.
#guard (groupOf landedThere).admins == [elena, bob, alice]
#guard (groupOf landedThere).proposals.map (·.due) == [none]
#guard (groupOf landedThere).coming == []

-- An open question about moving does not come along.
def overtaken : Server :=
  comes (comes (comes (gives (.empty 200) 9 (copy approved)) 9 elena) 9 franco) 9 gina
#guard (groupOf approved).proposals.length == 1
#guard serves overtaken && (groupOf overtaken).proposals.isEmpty

-- A server that serves the group takes no coming of it.
#guard !takes pairOfAdmins 9 alice (.come elsewhere 100)
-- A copy whose history puts the group here under another key waits.
#guard !serves (gives (.empty 300) 9 (copy flown))
-- A question that stays is what it was: identifier, proposer, change, approvals.
def asks (w : Server) := (groupOf w).proposals.map fun p =>
  (p.id, p.proposer, p.mutation, p.approvals)
#guard asks landedThere == asks pending && !(asks pending).isEmpty

/-! An election does not stay: with everybody heard an admin is present. -/

def quietAdmin : Server :=
  let w := does founded 0 alice (.add bob)
  let w := does w 5 bob .present
  does w 5 bob (.propose (.elect bob))

def electing : Server := comes (gives (.empty 200) 9 (copy quietAdmin)) 9 alice

#guard (groupOf quietAdmin).proposals.map (·.mutation) == [.elect bob]
#guard serves electing && (groupOf electing).proposals.isEmpty

/-! ### A longer copy

Before anybody has said it comes, a waiting server takes a longer copy: here
one in which Alice has removed Bob and Elena. It ends as a server that is given
that copy first. -/

def starts (w : Server) (there_ : Address) (c : List Op) : Bool :=
  (w.start C 1 yes 12 there_ alice c).isSome

def early : Server := gives (.empty 200) 12 (copy three)
def updated : Server := gives early 12 (copy removed)

#guard admins early == [elena, bob, alice] && admins updated == [alice]
#guard updated.state.chain alice ==
  (gives (.empty 200) 12 (copy removed)).state.chain alice
#guard !takes updated 12 bob (.come there 200)
#guard serves (comes updated 12 alice)

-- Once Bob has said it, no other copy is taken, the longer one included.
def signed : Server := comes early 12 bob
#guard !starts signed there (copy removed)
#guard recorded (gives signed 12 (copy removed)) == recorded signed
-- Nor the same copy again for another address.
#guard starts early elsewhere (copy three)
#guard !starts signed elsewhere (copy three)

-- A key changed at the waiting server stays, with a longer copy that has
-- nothing signed by that member since.
def rekeyed : Server :=
  ask early (.rotate ⟨bob, tipOf early.state bob, 21⟩)
#guard tipOf rekeyed.state bob != tipOf early.state bob
#guard tipOf (gives rekeyed 12 (copy removed)).state bob
  == tipOf rekeyed.state bob
#guard admins (gives rekeyed 12 (copy removed)) == [alice]

-- But a longer copy in which that member signed with the old key after the
-- first one was taken is refused, though a server that holds nothing takes it.
def busy : Server := does pairOfAdmins 9 bob (.app 7)
def rekeyedEarly : Server :=
  ask waiting (.rotate ⟨bob, tipOf waiting.state bob, 21⟩)
#guard starts (.empty 200) there (copy busy)
#guard starts waiting there (copy busy)
#guard !starts rekeyedEarly there (copy busy)

/-! A shared admin, and no proof

Bob says yes to the move on the old server, and afterwards says from the copy
that the group comes elsewhere. His history is one line: no two actions follow
the same one. -/

def shared : Server :=
  comes (comes (comes (gives (.empty 200) 9 (copy approved)) 9 bob) 9 elena) 9
    franco

#guard serves shared && placeOf shared == some there
#guard placeOf gone == some elsewhere
#guard (gone.state.kel bob).isPrefixOf (shared.state.kel bob)
#guard (shared.state.kel bob).length == (gone.state.kel bob).length + 1

-- What an admin said of one server does not count for another.
def other : Server := gives (.empty 300) 9 (copy (comes waiting 9 alice))
def told (w : Server) (x : Ident) : Server := does w 9 x (.come there 300)
#guard takes other 9 bob (.come there 300)
#guard !serves (told other bob)
#guard serves (told (told other bob) alice)

/-! ### A server that the group left

Five admins vote the group from this server to `elsewhere`. Somebody who holds
a copy from before the vote hands it back to this server: it is refused, and the
server goes on saying where the group went. A copy with everything it holds is
taken: it waits, and still says so. -/

def went (w : Server) : Option Address := w.wentTo C 1 alice
def waitsAt (w : Server) : Option Address := w.waits alice

#guard went gone == some elsewhere
-- a stranger with an old copy
#guard !(gone.start C 1 yes 9 there alice (copy quiet)).isSome
#guard went (gives gone 9 (copy quiet)) == some elsewhere
#guard !(gone.start C 1 yes 9 there alice (copy approved)).isSome

def back : Server := gives gone 9 (copy gone)
#guard !serves back && waitsAt back == some there && went back == some elsewhere
-- the old copy is refused while it waits, too
#guard !(back.start C 1 yes 9 there alice (copy quiet)).isSome
-- until the group has arrived here again; this server's key is 100
def returns (w : Server) (x : Ident) : Server := does w 9 x (.come there 100)
#guard went (returns (returns back elena) franco) == some elsewhere
def returned : Server := returns (returns (returns back elena) franco) gina
#guard serves returned && went returned == none && waitsAt returned == none

-- A server that knew nothing of the group is as before: it takes the old copy,
-- and says nothing of where the group was.
#guard waitsAt (gives (.empty 200) 9 (copy gone)) == some there
#guard went (gives (.empty 200) 9 (copy gone)) == none
#guard went waiting == none

end KelGroups.Sovereign.Flying
