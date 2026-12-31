/-
  KelGroups.Sovereign.GoingBackExample — a server is put back from an older
  file: with nothing signed on it since, with something signed, and with an
  admin who would use it to put the others out.
-/
import KelGroups.Sovereign.GoingBack
import KelGroups.Sovereign.FlyExample

namespace KelGroups.Sovereign.GoingBack

open KERI.Crypto
open Trace (alice bob)
open Moving (C yes there ask does recorded serves takes tipOf)
open Flying

/-! Three admins. Franco, a member, has read the group with one action more than
the file the server is put back from. -/

def whole : Server :=
  let w := does three 0 alice (.add franco)
  does w 1 bob .present
def late : Server := does (does whole 2 alice (.app 7)) 2 elena (.app 8)

def shown (w : Server) : List Action := w.state.chain alice
def lastOf (w : Server) : Digest := (head C (shown w)).getD 0
/-- Everybody here, and the last event of each one's own history. -/
def endsOf (w : Server) : List (Ident × Digest) :=
  [alice, bob, elena, franco].filterMap fun x => (tip C (w.state.kel x)).map (x, ·)
def reads (w : Server) : Known := ⟨lastOf w, admins w, [], endsOf w⟩
def franco's : Known := reads late

def asksOf (k : Known) (x : Ident) (w : Server) : Option Digest := k.asks C 1 x (shown w)
def goes (k : Known) (x : Ident) (w : Server) (said : Option Digest) : Bool :=
  k.takes C 1 x (w.state.shows alice) said
/-- Said yes to whatever is asked, and to the last action too. -/
def goesAtAll (k : Known) (x : Ident) (w : Server) : Bool :=
  goes k x w (asksOf k x w) || goes k x w (some (lastOf w))

#guard admins late == [elena, bob, alice] && recorded late == recorded whole + 2

/-! ### Nothing was signed since: what was lost is given back -/

-- The server is `whole` again. Franco's device does not go back.
#guard !goesAtAll franco's franco whole
def given (w : Server) (c : List Op) : Option Server := w.regain C 1 yes 9 alice c
#guard (given whole (copy late)).map recorded == some (recorded late)
#guard (given whole (copy late)).any fun w => serves w && goes franco's franco w none
-- It takes nothing away, and nothing of what it does not serve.
#guard (given late (copy whole)).isNone
#guard (given waiting (copy pairOfAdmins)).isNone

/-! ### Somebody replaced a stolen key, and nothing was signed since

The server is put back from a file of before. It has every action of the group,
and takes what the old key signs: only the change of key is gone. -/

def replaced : Server := ask whole (.rotate ⟨bob, tipOf whole.state bob, 21⟩)
#guard shown replaced == shown whole && serves whole && takes whole 3 bob .present
-- Franco had read the change. Nothing the server shows is taken, with or
-- without what whoever has the old key signs there.
#guard goes (reads whole) franco replaced none
#guard !goesAtAll (reads replaced) franco whole
#guard !goesAtAll (reads replaced) franco (does whole 3 bob .present)
-- Given a copy with the change, the server has it again, and he goes on.
def withChange : List Op := copy whole ++ [.rotate ⟨bob, tipOf whole.state bob, 21⟩]
#guard (given whole withChange).any fun w => goes (reads replaced) franco w none
-- He had read only the actions: that rule would have let the old key back in.
#guard goes { reads replaced with ends := [] } franco whole none

/-! ### Somebody signed since: two histories -/

def forked : Server := does whole 3 bob (.app 9)
#guard (given forked (copy late)).isNone && (given late (copy forked)).isNone
#guard !goesAtAll franco's franco forked

-- The admins choose the history where Bob signed. Whoever runs the server
-- starts it again from there, and they say that the group comes.
def chosen : Server := gives (.empty 200) 9 (copy forked)
def first : Server := comes chosen 9 alice
def second : Server := comes first 9 bob
#guard !serves first && serves second
#guard !goesAtAll franco's franco first
-- Two of three: Franco is asked, and goes there with a yes, not without.
#guard (asksOf franco's franco second).isSome
#guard goes franco's franco second (asksOf franco's franco second)
#guard !goes franco's franco second none
#guard !goes franco's franco second (some (lastOf forked))
-- Elena, an admin who signed on neither side, is the second with Alice.
#guard (asksOf (reads late) elena second).isSome
-- Who had read the arrival is not taken back by it: what is lost after it
-- asks for another.
def after : Server := does second 9 alice (.app 10)
def knows : Known := { reads after with arrived := (asksOf franco's franco second).toList }
#guard !goesAtAll knows franco second

/-! ### One admin alone, with a server that helps

Bob and Elena are silent on the history Alice makes from the older file: she
removes them after the wait, is the only admin there, and says alone that the
group comes. The group arrives, for that history. Franco's device knew three
admins, and does not go. -/

def made : Server := comes (gives (.empty 200) 12 (copy removed)) 12 alice
#guard admins made == [alice] && serves made
def knewThree : Known := reads (does three 1 elena (.app 7))
#guard !goesAtAll knewThree franco made
-- Not even where she goes on signing.
#guard !goesAtAll knewThree franco (does made 13 alice (.app 11))
-- To count the admins of the history shown would have let her.
#guard (group C 1 (shown made)).moreThanHalf [alice]

/-! ### Where the group was here already

It came to `there` once, and that server breaks down in its turn. The history
puts the group there already, so a start would serve it with nobody's word: a
start over waits, and the same two admins say it again. -/

def broke : Server := does (does second 10 alice (.app 12)) 10 bob (.app 13)
def fileOf : Server := does second 10 elena (.app 14)
def over (w : Server) (c : List Op) : Server := ask w (.startOver 11 there alice c)
def again : Server := over (.empty 200) (copy fileOf)
#guard serves (gives (.empty 200) 11 (copy fileOf))
#guard !serves again && recorded again == recorded fileOf
#guard !takes again 11 alice (.app 7)
def oneSaid : Server := does again 11 alice (.come there 200)
def twoSaid : Server := does oneSaid 11 bob (.come there 200)
#guard !serves oneSaid && serves twoSaid && takes twoSaid 11 elena .present
-- Who had read `broke` knew the first arrival, and is asked about the second.
def readBroke : Known :=
  { reads broke with arrived := (asksOf franco's franco second).toList }
#guard !goesAtAll readBroke franco fileOf && !goesAtAll readBroke franco oneSaid
#guard goes readBroke franco twoSaid (asksOf readBroke franco twoSaid)
-- What the server holds is not started over.
#guard recorded (over fileOf (copy broke)) == recorded fileOf
-- Only a server that waits takes it: one that serves the group does not.
#guard !takes second 10 elena (.come there 200)

end KelGroups.Sovereign.GoingBack
