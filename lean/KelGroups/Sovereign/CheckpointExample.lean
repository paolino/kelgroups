/-
  KelGroups.Sovereign.CheckpointExample — the group of `Example`, given on by
  its checkpoint; and what goes wrong when the checkpoint has less.
-/
import KelGroups.Sovereign.Checkpoint
import KelGroups.Sovereign.Example

namespace KelGroups.Sovereign.CheckpointExample

open KERI.Crypto KelGroups.Sovereign.Trace

/-- `concrete`, where a rotation is good when it brings a key of ten more than
    the one before: enough to have keys that are replaced. -/
def last (k : Nat) : Event → Nat
  | .icp e => e.body
  | .rot r => r.body
  | .ixn _ => k

def D : Assumptions := { concrete with rotOk := fun kel r => r.body == kel.foldl last 0 + 10 }

def keys : Keys D := ⟨Nat, 0, last, fun k r => r.body == k + 10, fun _ _ => rfl⟩

/-- The application counts the data it has been given, and takes only what is
    more than that. -/
def count : List Action → Nat := fun chain => chain.foldl (fun n _ => n + 1) 0
def judge : Judge := fun chain a =>
  match a.payload with
  | .app d => decide (count chain < d)
  | _ => true
def judged : Judged judge :=
  ⟨Nat, 0, fun n _ => n + 1, fun n a =>
    match a.payload with
    | .app d => decide (n < d)
    | _ => true, fun _ a => by cases h : a.payload <;> simp [judge, count, h]⟩

def at' (s : State) (op : Op) : State := step D 1 judge s op
def act (s : State) (x : Ident) (p : Payload) (t : Nat) : Action :=
  ⟨x, alice, (tip D (s.kel x)).getD 0, p, head D (s.chain alice), t, x⟩
def does (s : State) (x : Ident) (p : Payload) (t : Nat) : State := at' s (.admit t (act s x p t))

/-- Alice founds, Bob comes, changes his key and leaves. -/
def t1 : State := at' (at' State.empty (.host icpA)) (.host icpB)
def t2 : State := does t1 alice (.genesis ⟨30, 20, .atLeast 1 2, 1⟩ 100) 0
def t3 : State := does t2 alice (.add bob) 1
def t4 : State := at' t3 (.rotate ⟨bob, (tip D (t3.kel bob)).getD 0, 30⟩)
def t5 : State := does t4 bob .leave 2

#guard (t5.chain alice).length == 3
#guard (group D 1 (t5.chain alice)).members == [alice]

def cp (s : State) : Brief keys judged := (s.brief keys judged 1).only alice
def takes (b : Brief keys judged) (op : Op) : Bool := (b.perform 1 op).isSome
def takesToo (s : State) (op : Op) : Bool := (perform D 1 judge s op).isSome

-- What comes after is taken, and refused, as with the history: data the
-- application takes and data it does not, a stale action, somebody not there.
def three : Op := .admit 3 (act t5 alice (.app 4) 3)
def two : Op := .admit 3 (act t5 alice (.app 3) 3)
def stale : Op := .admit 3 (act t3 alice (.app 4) 3)
def gone : Op := .admit 3 (act t5 bob .present 3)
#guard takes (cp t5) three && takesToo t5 three
#guard !takes (cp t5) two && !takesToo t5 two
#guard !takes (cp t5) stale && !takesToo t5 stale
#guard !takes (cp t5) gone && !takesToo t5 gone
-- The group cannot be founded a second time.
#guard !takes (cp t5) (.admit 3 (act t1 alice (.genesis ⟨30, 20, .atLeast 1 2, 1⟩ 100) 3))

/-! ### Who left is not forgotten

Bob had replaced a key that somebody has taken. A checkpoint without him takes
his first event again, as of somebody never heard of, and with it the old key:
whoever has that comes back in his name. -/

def withoutBob : Brief keys judged :=
  { cp t5 with person := fun x => if x = bob then none else (cp t5).person x }
#guard !takes (cp t5) (.host icpB) && !takesToo t5 (.host icpB)
#guard takes withoutBob (.host icpB)
def bobAgain : Brief keys judged := (withoutBob.perform 1 (.host icpB)).getD withoutBob
def keyOf (b : Brief keys judged) (x : Ident) : Option Nat := (b.person x).map (·.keys)
#guard keyOf (cp t5) bob == some 30
#guard keyOf bobAgain bob == some 20

/-! ### Who has signed -/

def says (x : Ident) (print : Nat) (admins : List Ident) : Vouch := ⟨x, 9, print, admins⟩
def three' : List Ident := [1, 2, 3]
#guard !vouchedEnough 9 7 [says 1 7 three']
#guard vouchedEnough 9 7 [says 2 7 three', says 1 7 three']
-- Not the same one twice, nor another print, nor who is no admin.
#guard !vouchedEnough 9 7 [says 1 7 three', says 1 7 three']
#guard !vouchedEnough 9 7 [says 2 8 three', says 1 7 three']
#guard !vouchedEnough 9 7 [says 4 7 three', says 1 7 three']
-- Two of four are not more than half; one is, where there is one.
#guard !vouchedEnough 9 7 [says 2 7 [1, 2, 3, 4], says 1 7 [1, 2, 3, 4]]
#guard vouchedEnough 9 7 [says 1 7 [1]]

end KelGroups.Sovereign.CheckpointExample
