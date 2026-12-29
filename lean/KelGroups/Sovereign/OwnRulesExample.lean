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

def isFirst (k : Option (Key Kind)) : Bool := k.any (·.kind == .first)

/-- Whether the key an event brings is of a kind. -/
def brings (kind : Option (Key Kind) → Bool) : Event → Bool
  | .icp i => kind ((reads i.body).map (·.key))
  | .rot r => kind ((reads r.body).map (·.key))
  | .ixn _ => true

/-- Today's rules on the group, with keys of any kind. -/
def any : Own :=
  { first C 1 yes with
    signed := fun kel a => S.eventOk kel (.ixn a) && tip C kel == some a.p
    takes := fun s now a => (first (S.at base s) 1 yes).takes s now a }

/-- The first version knows the first kind alone. -/
def one : Own := { any with keyOk := fun kel e => any.keyOk kel e && brings isFirst e }

/-- The second wants actions signed by keys of the second kind. A change to the key
    promised before is taken whatever its kind; a new identity starts with the
    second. -/
def two : Own :=
  { any with
    keyOk := fun kel e => any.keyOk kel e &&
      match e with
      | .icp _ => brings isSecond e
      | _ => true
    signed := fun kel a => any.signed kel a && isSecond (S.keyOf kel) }

/-- The same again, but a change to a key of the first kind is refused. -/
def hard : Own :=
  { two with keyOk := fun kel e => two.keyOk kel e && brings isSecond e }

def older : Has := ⟨fun v => if v = 1 then some one else none, [1]⟩
def newer : Has :=
  ⟨fun v => if v = 1 then some one else if v = 2 then some two else none, [1, 2]⟩
/-- The second version refuses what the third takes again. -/
def harder : Has :=
  ⟨fun v => if v = 1 then some one else if v = 2 then some hard
    else if v = 3 then some two else none, [1, 2, 3]⟩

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

/-- What Alice signs, with this key, to put a version in force. -/
def asksFor (v : Nat) (k : Key Kind) : List (State → Op) :=
  [ says alice k (.propose (.configure (settings v))),
    fun s => says alice k (.approve ((head C (s.chain alice)).getD 0)) s ]

def asks : List (State → Op) := asksFor 2 ⟨.first, 10⟩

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
-- It is the same when he made the change before the vote.
#guard stop (serves newer together
  ([turns bob 210] ++ asks ++ [turns bob 220, says bob ⟨.second, 22⟩ .present])) == none
-- Rules that refuse the change leave him out, before or after the vote; Alice goes on.
#guard stop (serves harder together (asks ++ [turns bob 210])) == some .notYet
#guard stop (serves harder together
  ([turns bob 210] ++ asks ++ [turns bob 220, says bob ⟨.second, 22⟩ .present]))
  == some .notRight
#guard stop (serves harder together
  (asks ++ [turns alice 110, says alice ⟨.second, 11⟩ .present])) == none
-- He is back when she puts in force a version that takes it.
#guard stop (serves harder together
  ([turns bob 210] ++ asks ++ [turns bob 220, turns alice 110] ++ asksFor 3 ⟨.second, 11⟩
    ++ [says bob ⟨.second, 22⟩ .present])) == none

/-! ### Nobody can change key too early -/

-- Alice has promised a key that the second version takes and the first does not know.
-- Before the vote the change is not recorded, so she is not locked out: she votes with
-- the key she has, and changes after.
#guard stop (serves newer together [turns alice 110]) == some .notYet
#guard stop (serves newer together
  (asks ++ [turns alice 110, says alice ⟨.second, 11⟩ .present])) == none
-- A server that has the first version alone does not know the key.
#guard stop (serves older together [turns alice 110]) == some .unknown

/-! ### The order things arrive in decides nothing -/

/-- Alice alone, with nobody else's identity on the server. -/
def alone : List (State → Op) :=
  [fun _ => .host (inceptionOf alice), says alice ⟨.first, 10⟩ (.genesis (settings 1) 100)]

def comes (x : Ident) (_ : State) : Op := .host (inceptionOf x)

-- Bob's first key is of the first kind. Added by the first version he is in, and
-- stays in after the vote, though he had signed nothing yet.
#guard stop (serves newer State.empty (alone ++ [comes bob,
  says alice ⟨.first, 10⟩ (.add bob)] ++ asks
    ++ [turns bob 210, turns bob 220, says bob ⟨.second, 22⟩ .present])) == none
-- Added after the vote he is not taken, whether his identity came before it or after.
#guard stop (serves newer State.empty (alone ++ [comes bob] ++ asks
  ++ [turns alice 110, says alice ⟨.second, 11⟩ (.add bob)])) == some .notRight
#guard stop (serves newer State.empty (alone ++ asks ++ [comes bob]
  ++ [turns alice 110, says alice ⟨.second, 11⟩ (.add bob)])) == some .notRight
-- Who starts with the second kind is.
#guard stop (serves newer State.empty (alone ++ [fun _ => .host (inceptionOf 4)] ++ asks
  ++ [turns alice 110, says alice ⟨.second, 11⟩ (.add 4)])) == none
-- The copy of a group that went through the vote is right by the histories alone,
-- for who has the version, and for nobody else.
#guard (serves newer together (asks ++ [turns bob 210, turns bob 220])).toOption.map
  (fun s => (judged Config.rules newer s.kel Group.none (s.chain alice),
    judged Config.rules older s.kel Group.none (s.chain alice))) == some (true, true)
#guard (serves newer together (asks ++ [turns alice 110,
  says alice ⟨.second, 11⟩ .present])).toOption.map
  (fun s => (judged Config.rules newer s.kel Group.none (s.chain alice),
    judged Config.rules older s.kel Group.none (s.chain alice))) == some (true, false)

/-! ### A group founded with the newest rules -/

-- The founding action is met by the version it names: a first key of the first
-- kind is not enough for the second version, though the server took the identity.
#guard stop (serves newer hosted [says alice ⟨.first, 10⟩ (.genesis (settings 1) 100)]) == none
#guard stop (serves newer hosted [says alice ⟨.first, 10⟩ (.genesis (settings 2) 100)])
  == some .notRight
#guard stop (serves older hosted [says alice ⟨.first, 10⟩ (.genesis (settings 2) 100)])
  == some .newer

-- A group is founded once, whatever version is named, and a key that no version here
-- takes is said to be unknown, not false.
#guard stop (serves newer together [says alice ⟨.first, 10⟩ (.genesis (settings 9) 100)])
  == some .notRight
#guard stop (serves newer hosted [says alice ⟨.first, 10⟩ (.genesis (settings 9) 100)])
  == some .newer
#guard stop (serves newer hosted [comes 3]) == some .unknown

/-! ### The theorems on these versions -/

theorem newer_extends : Extends newer older where
  rules := by
    intro v own h
    simp only [older] at h
    split at h
    · next one_ => simpa [newer, one_] using h
    · cases h
  known := by intro v hv; simp_all [older, newer]
  oldest := by intro v hv; simpa [older, newer] using hv

/-- The second version keeps the promises. -/
theorem two_keeps : KeepsPromises S C two := by
  intro kel r ok tipped
  show ((S.eventOk kel (.rot r) && tip C kel == some r.p) && true) = true
  simp [ok, tipped]

theorem any_checks : Checks S C any := by
  intro kel r ok
  have ok : (S.eventOk kel (.rot r) && tip C kel == some r.p) = true := ok
  simpa using ok

theorem one_checks : Checks S C one := fun kel r ok =>
  any_checks kel r (Bool.and_eq_true_iff.mp ok).1

/-- So it takes every change the first one took, as `nobody_is_locked_out` asks. -/
theorem two_takes : Takes one two := keeping_takes S C one_checks two_keeps

/-- The harder one does not. -/
theorem hard_does_not_keep : ¬ KeepsPromises S C hard := by
  intro keeps
  have := keeps (together.kel bob) ⟨bob, (tip C (together.kel bob)).getD 0, 210⟩
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

end KelGroups.Sovereign.OwnRules.Example
