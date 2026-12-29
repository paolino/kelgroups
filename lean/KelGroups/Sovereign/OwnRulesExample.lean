/-
  KelGroups.Sovereign.OwnRulesExample — the group of Alice and Bob adopts rules
  that want keys of the second kind. The version is read where the settings have
  the application's, for the example alone.
-/
import KelGroups.Sovereign.OwnRules
import KelGroups.Sovereign.KindsExample

namespace KelGroups.Sovereign.OwnRules.Example

open Kinded

/-- Whether a key is of the second kind. -/
def isSecond (k : Option (Key Kind)) : Bool := k.any (·.kind == .second)

/-- Today's rules. -/
def one : Own :=
  { first C 1 yes with takes := fun s now a => (first (S.at base s) 1 yes).takes s now a }

/-- The same with actions signed only by keys of the second kind. The key promised
    before is taken whatever its kind; a new identity starts with the second. -/
def two : Own :=
  { one with
    keyOk := fun kel e => one.keyOk kel e &&
      match e with
      | .icp i => isSecond ((reads i.body).map (·.key))
      | _ => true
    takes := fun s now a => one.takes s now a && isSecond (S.keyOf (s.kel a.signer)) }

/-- The same again, but a change to a key of the first kind is refused. -/
def hard : Own :=
  { two with
    keyOk := fun kel e => two.keyOk kel e &&
      match e with
      | .rot r => isSecond ((reads r.body).map (·.key))
      | _ => true }

def older : Has := ⟨fun v => if v = 1 then some one else none, [1]⟩
def newer : Has :=
  ⟨fun v => if v = 1 then some one else if v = 2 then some two else none, [1, 2]⟩
def harder : Has :=
  ⟨fun v => if v = 1 then some one else if v = 2 then some hard else none, [1, 2]⟩

/-- What a server that has these versions does with one operation after another;
    the first it does not take ends it. -/
def serves (has : Has) (s : State) : List (State → Op) → Except Stop State
  | [] => .ok s
  | op :: rest => (serve Config.rules has s (op s)).bind fun s => serves has s rest

def says (x : Ident) (k : Key Kind) (payload : Payload) (s : State) : Op :=
  .admit 0 (by_ s x k payload)

def turns (x : Ident) (body : Nat) (s : State) : Op := rotation s x body

def stop : Except Stop State → Option Stop
  | .error why => some why
  | .ok _ => none

def settings (v : Nat) : Config := ⟨3, 2, .atLeast 1 2, v⟩

/-- What Alice signs to propose the second version, once Bob is in. -/
def asks : List (State → Op) :=
  [ says alice ⟨.first, 10⟩ (.propose (.configure (settings 2))),
    fun s => says alice ⟨.first, 10⟩ (.approve ((head C (s.chain alice)).getD 0)) s ]

def adopted (has : Has) : Except Stop State := serves has together asks

def versionNow (s : State) : Option Nat :=
  (groupBy Config.rules newer (s.chain alice)).map (·.config.rules)

-- What was built with today's rules is met by the first version, and the vote
-- is signed the old way.
#guard (groupBy Config.rules older (together.chain alice)).isSome
#guard (adopted newer).toOption.bind versionNow == some 2
-- A server without the second version takes the vote too, and stops there: it shows
-- the group no more, and says that it is behind, not that the action is false.
#guard (adopted older).toOption.bind versionNow == some 2
#guard (adopted older).toOption.map (fun s =>
  (shown Config.rules older (s.chain alice) 5).isSome) == some false
#guard (adopted newer).toOption.map (fun s =>
  (shown Config.rules newer (s.chain alice) 5).isSome) == some true
#guard stop (serves older together (asks ++ [says bob ⟨.first, 20⟩ .present])) == some .newer
#guard stop (serves older together (asks ++ [turns alice 110])) == some .newer
#guard stop (serves newer together (asks ++ [says bob ⟨.first, 20⟩ .present])) == some .notRight

-- Alice has promised a key of the second kind: one change and she goes on.
#guard stop (serves newer together
  (asks ++ [turns alice 110, says alice ⟨.second, 11⟩ .present])) == none
-- Bob has promised another of the first. The change is taken all the same, he
-- cannot act with it, and the one after brings him to the second kind.
#guard stop (serves newer together
  (asks ++ [turns bob 210, says bob ⟨.first, 21⟩ .present])) == some .notRight
#guard stop (serves newer together
  (asks ++ [turns bob 210, turns bob 220, says bob ⟨.second, 22⟩ .present])) == none
-- Rules that refuse the change leave him out for ever; Alice goes on.
#guard stop (serves harder together (asks ++ [turns bob 210])) == some .notRight
#guard stop (serves harder together
  (asks ++ [turns alice 110, says alice ⟨.second, 11⟩ .present])) == none

-- A newcomer comes with the second kind, or not at all.
#guard stop (serves newer together (asks ++ [fun _ => .host (inceptionOf 4)])) == none

/-! ### A group founded with the newest rules -/

-- The founding action is met by the version it names: a first key of the first
-- kind is not enough for the second version, though the server took the identity.
#guard stop (serves newer hosted [says alice ⟨.first, 10⟩ (.genesis (settings 1) 100)]) == none
#guard stop (serves newer hosted [says alice ⟨.first, 10⟩ (.genesis (settings 2) 100)])
  == some .notRight
#guard stop (serves older hosted [says alice ⟨.first, 10⟩ (.genesis (settings 2) 100)])
  == some .newer

/-! ### The theorems on these versions -/

theorem newer_extends : Extends newer older where
  rules := by
    intro v own h
    simp only [older] at h
    split at h
    · next one_ => simpa [newer, one_] using h
    · cases h
  known := by intro v hv; simp_all [older, newer]

/-- The second version keeps the promises, so in it everybody goes on. -/
theorem two_keeps : KeepsPromises S C two := by
  intro kel r ok tipped
  show ((S.eventOk kel (.rot r) && tip C kel == some r.p) && true) = true
  simp [ok, tipped]

/-- The harder one does not. -/
theorem hard_does_not_keep : ¬ KeepsPromises S C hard := by
  intro keeps
  have := keeps (together.kel bob) ⟨bob, (tip C (together.kel bob)).getD 0, 210⟩
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

end KelGroups.Sovereign.OwnRules.Example
