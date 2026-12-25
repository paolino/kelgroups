/-
  KelGroups.Sovereign.Example — a concrete instance of the assumptions
  structure (so the theorems' hypotheses are satisfiable) and an evaluated
  trace through admission.
-/
import KelGroups.Sovereign.Admission

namespace KelGroups.Sovereign

open KERI.Crypto

/-- An injective pairing of naturals: `a + b` is recoverable as the integer
    square root, since `a ≤ a + b`. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b) + a

/-- Injective encoding of a list; every element is below the code. -/
def encList : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (encList xs) + 1

def encOpt : Option Nat → Nat
  | none => 0
  | some d => d + 1

def encThreshold : ThresholdRule → Nat
  | .atLeast n d => encList [0, n, d]
  | .moreThan n d => encList [1, n, d]

def encConfig (c : Config) : Nat := encList [c.silence, c.wait, encThreshold c.threshold, c.rules]

def encMutation : Mutation → Nat
  | .remove x => encList [0, x]
  | .grant x => encList [1, x]
  | .revoke x => encList [2, x]
  | .configure c => encList [3, encConfig c]
  | .elect x => encList [4, x]
  | .move a => encList [5, a]

def encPayload : Payload → Nat
  | .genesis c => encList [0, encConfig c]
  | .add x => encList [1, x]
  | .propose m => encList [2, encMutation m]
  | .approve i => encList [3, i]
  | .leave => encList [4]
  | .present => encList [5]
  | .app d => encList [6, d]

/-- Events are told apart by list length (4, 3, 7); digest-valued fields come
    first, where they are squared least, to keep codes small. -/
def encEvent : Event → Nat
  | .icp e => encList [e.body, e.pfx, encOpt e.group, encOpt e.intro]
  | .rot r => encList [r.p, r.pfx, r.body]
  | .ixn a =>
    encList [a.p, encOpt a.prev, encPayload a.payload, a.gid, a.signer, a.time, a.sig]

theorem pair_lt {a b t : Nat} (h : a + b < t) : pair a b < t * t := by
  unfold pair
  have h1 : (a + b + 1) * (a + b + 1) ≤ t * t := Nat.mul_self_le_mul_self h
  have h2 : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + 2 * (a + b) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  generalize (a + b) * (a + b) = q at h2
  omega

theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have hst : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hl | he | hg
    · have := pair_lt (b := b) hl; unfold pair at h this
      generalize (c + d) * (c + d) = q at h this; omega
    · exact he
    · have := pair_lt (a := c) (b := d) hg; unfold pair at h this
      generalize (a + b) * (a + b) = q at h this; omega
  unfold pair at h; rw [hst] at h
  generalize (c + d) * (c + d) = q at h
  omega

theorem le_pair_left (a b : Nat) : a ≤ pair a b := by unfold pair; omega

theorem le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair; have := Nat.le_mul_self (a + b); omega

theorem encList_inj : ∀ l l' : List Nat, encList l = encList l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encList] at h
  | _ :: _, [], h => by simp [encList] at h
  | x :: xs, y :: ys, h => by
    simp only [encList, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h'⟩ := pair_inj h
    rw [encList_inj xs ys h']

theorem lt_encList : ∀ {x : Nat} {l : List Nat}, x ∈ l → x < encList l
  | x, y :: ys, h => by
    simp only [encList]
    rcases List.mem_cons.mp h with rfl | h
    · have := le_pair_left x (encList ys); omega
    · have := lt_encList h; have := le_pair_right y (encList ys); omega

theorem encOpt_inj {o o' : Option Nat} (h : encOpt o = encOpt o') : o = o' := by
  cases o <;> cases o' <;> simp_all [encOpt]

theorem encThreshold_inj {t t' : ThresholdRule} (h : encThreshold t = encThreshold t') :
    t = t' := by
  cases t <;> cases t' <;> (simp only [encThreshold] at h; have := encList_inj _ _ h; simp_all)

theorem encConfig_inj {c c' : Config} (h : encConfig c = encConfig c') : c = c' := by
  have := encList_inj _ _ h
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨h1, h2, h3, h4⟩ := this
  cases c; cases c'
  simp only at h1 h2 h3 h4
  subst h1 h2 h4
  rw [encThreshold_inj h3]

theorem encMutation_inj {m m' : Mutation} (h : encMutation m = encMutation m') : m = m' := by
  cases m <;> cases m' <;> (simp only [encMutation] at h; have := encList_inj _ _ h; simp_all)
  exact encConfig_inj this

theorem encPayload_inj {p p' : Payload} (h : encPayload p = encPayload p') : p = p' := by
  cases p <;> cases p' <;>
    first | rfl | (simp only [encPayload] at h; have := encList_inj _ _ h; simp_all)
  · exact encConfig_inj this
  · exact encMutation_inj this

theorem encEvent_inj (e e' : Event) (h : encEvent e = encEvent e') : e = e' := by
  cases e with
  | icp i =>
    cases e' with
    | icp i' =>
      simp only [encEvent] at h
      have := encList_inj _ _ h
      simp only [List.cons.injEq, and_true] at this
      cases i; cases i'
      simp_all
      exact ⟨encOpt_inj this.2.2.1, encOpt_inj this.2.2.2⟩
    | _ => simp only [encEvent] at h; have := encList_inj _ _ h; simp_all
  | rot r =>
    cases e' <;> (simp only [encEvent] at h; have := encList_inj _ _ h; simp_all)
    cases r; simp_all
  | ixn a =>
    cases e' with
    | ixn a' =>
      simp only [encEvent] at h
      have := encList_inj _ _ h
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := this
      cases a; cases a'
      simp only at h1 h2 h3 h4 h5 h6 h7
      subst h1 h4 h5 h6 h7
      rw [encOpt_inj h2, encPayload_inj h3]
    | _ => simp only [encEvent] at h; have := encList_inj _ _ h; simp_all

theorem encEvent_no_self_p (e : Event) : e.p ≠ some (encEvent e) := by
  cases e with
  | icp _ => simp [Event.p]
  | rot r =>
    have hlt : r.p < encEvent (.rot r) := lt_encList (l := [r.p, r.pfx, r.body]) (by simp)
    intro h; rw [Option.some.inj h] at hlt; exact Nat.lt_irrefl _ hlt
  | ixn a =>
    have hlt : a.p < encEvent (.ixn a) :=
      lt_encList (l := [a.p, encOpt a.prev, encPayload a.payload, a.gid, a.signer, a.time, a.sig])
        (by simp)
    intro h; rw [Option.some.inj h] at hlt; exact Nat.lt_irrefl _ hlt

theorem encEvent_no_self_prev (a : Action) : a.prev ≠ some (encEvent (.ixn a)) := by
  intro h
  have hlt : encOpt a.prev < encEvent (.ixn a) :=
    lt_encList (l := [a.p, encOpt a.prev, encPayload a.payload, a.gid, a.signer, a.time, a.sig])
      (by simp)
  generalize encEvent (.ixn a) = E at hlt h
  rw [h] at hlt
  simp only [encOpt] at hlt; omega

/-- The inceptions of the people below, by their identifiers: Alice, Bob, who
    asked to join her group, Carol, who asked to join a group 9, and Dave. -/
def made : Ident → Option Inception
  | 1 => some ⟨1, none, none, 10⟩
  | 2 => some ⟨2, some 1, some 1, 20⟩
  | 3 => some ⟨3, some 9, none, 30⟩
  | 4 => some ⟨4, none, none, 40⟩
  | _ => none

/-- A concrete witness: injective digests; a signature verifies iff it is the
    signer's own (abstract) key; an inception is valid for whom it was made and every
    rotation is; a SAID of the signer
    and its KEL link only, to keep group ids small. -/
def concrete : Assumptions where
  digest := encEvent
  sigOk a := a.sig == a.signer
  icpOk e := made e.pfx == some e
  rotOk _ _ := true
  digest_inj := encEvent_inj
  no_self_p := encEvent_no_self_p
  no_self_prev := encEvent_no_self_prev
  icp_unique e e' h h' same := by
    have h := beq_iff_eq.mp h
    rw [same, beq_iff_eq.mp h'] at h
    exact (Option.some.inj h).symm
  icp_no_self e h := by
    have h := beq_iff_eq.mp h
    unfold made at h
    split at h <;> cases h <;> simp

/-! ## Evaluated admission trace

Alice creates a group and adds Bob; Bob acts, rotates, and re-signs a stale
action; a forged signature (refused for that reason alone), a replay and
Alice leaving as the last admin are refused. -/

namespace Trace

def C := concrete
def alice : Ident := 1
def bob : Ident := 2
def icpA : Inception := ⟨alice, none, none, 10⟩
def icpB : Inception := ⟨bob, some alice, some 1, 20⟩
def tipOf (s : State) (i : Ident) : Digest := (tip C (s.kel i)).getD 0
def headOf (s : State) (g : GroupId) : Option Digest := head C (s.chain g)
def yes : Judge := fun _ _ => true
def admitAt (s : State) (a : Action) : Option State := admit C 1 yes a.time s a
def stepAt (s : State) (a : Action) : State := step C 1 yes s (.admit a.time a)

def s1 : State := step C 1 yes (step C 1 yes State.empty (.host icpA)) (.host icpB)

def gen0 : Action :=
  ⟨alice, 0, tipOf s1 alice, .genesis ⟨3, 2, .atLeast 1 2, 1⟩, none, 0, alice⟩
def gen : Action := { gen0 with gid := alice }
def g : GroupId := gen.gid
def s2 : State := stepAt s1 gen

def addBob : Action := ⟨alice, g, tipOf s2 alice, .add bob, headOf s2 g, 0, alice⟩
def s3 : State := stepAt s2 addBob

def bobAct : Action := ⟨bob, g, tipOf s3 bob, .app 7, headOf s3 g, 1, bob⟩
def s4 : State := stepAt s3 bobAct

def rotB : Rotation := ⟨bob, tipOf s4 bob, 21⟩
def s5 : State := step C 1 yes s4 (.rotate rotB)

/-- Bob's next action, signed against his tip from before the rotation. -/
def bobStale : Action := ⟨bob, g, tipOf s4 bob, .app 8, headOf s5 g, 2, bob⟩
/-- The same action re-signed against the new tip. -/
def bobFresh : Action := { bobStale with p := tipOf s5 bob }

/-- `bobFresh` carrying a signature that is not Bob's. -/
def bobForged : Action := { bobFresh with sig := alice }
/-- The same instance with every signature accepted: admission under it differs
    from admission under `C` only in the signature condition. -/
def anySig : Assumptions := { concrete with sigOk := fun _ => true }

/-- Alice leaves while she is the only admin. -/
def aliceLeaves : Action := ⟨alice, g, tipOf s4 alice, .leave, headOf s4 g, 2, alice⟩

#guard (host C State.empty icpA).isSome
#guard (admitAt s1 gen).isSome
#guard (admitAt s2 addBob).isSome
#guard (admitAt s3 bobAct).isSome
#guard (rotate C s4 rotB).isSome
#guard (s5.chain g).length == 3
#guard (admitAt s5 bobStale).isNone
#guard (admitAt s5 bobFresh).isSome
#guard (admitAt s5 bobForged).isNone
#guard (admit anySig 1 yes bobForged.time s5 bobForged).isSome
#guard (admitAt s5 bobAct).isNone
#guard (admitAt s4 aliceLeaves).isNone

/-! ### An identity is for one group

Carol asked to join a group of hers, 9. Dave founds his own. -/

def carol : Ident := 3
def dave : Ident := 4
def hostAt (s : State) (e : Inception) : State := step C 1 yes s (.host e)
def s6 : State := hostAt (hostAt s4 ⟨carol, some 9, none, 30⟩) ⟨dave, none, none, 40⟩
def adds (x : Ident) : Action := ⟨alice, g, tipOf s6 alice, .add x, headOf s6 g, 2, alice⟩
def founds (x : Ident) (gid : GroupId) : Action :=
  ⟨x, gid, tipOf s6 x, .genesis ⟨3, 2, .atLeast 1 2, 1⟩, none, 2, x⟩

-- Alice can add neither, nor somebody the server never heard of.
#guard (admitAt s6 (adds carol)).isNone
#guard (admitAt s6 (adds dave)).isNone
#guard (admitAt s6 (adds 5)).isNone
-- Carol founds nothing: not her group, nor one named after her.
#guard (admitAt s6 (founds carol 9)).isNone
#guard (admitAt s6 (founds carol carol)).isNone
-- Dave founds the group with his identifier and no other, and once.
#guard (admitAt s6 (founds dave dave)).isSome
#guard (admitAt s6 (founds dave 9)).isNone
#guard (admitAt (stepAt s6 (founds dave dave)) (founds dave dave)).isNone
-- not even with an action that goes on from his last one, alone or after the group's.
def s7 : State := stepAt s6 (founds dave dave)
def again (prev : Option Digest) : Action :=
  ⟨dave, dave, tipOf s7 dave, .genesis ⟨3, 2, .atLeast 1 2, 1⟩, prev, 2, dave⟩
#guard (s7.chain dave).length == 1
#guard (admitAt s7 (again none)).isNone
#guard (admitAt s7 (again (headOf s7 dave))).isNone
-- Nobody has an identifier with another inception, here or elsewhere.
#guard (host C s6 { icpB with group := none }).isNone
#guard (host C State.empty { icpB with group := none }).isNone
#guard (host C State.empty ⟨7, some 7, none, 31⟩).isNone

end Trace

/-! ## The rules of a group that never stalls

Times are plain numbers; read them as days. A proposal's id is written in the
`p` field of the action that opens it, so that ids stay small. Each wait ends
`skew + wait` after the recorded action that started it. -/

namespace Scenario

def alice : Ident := 1
def bob : Ident := 2
def carol : Ident := 3
def dave : Ident := 4
def erin : Ident := 5
def frank : Ident := 6
def gina : Ident := 7
def hank : Ident := 8

def cfg (silence wait : Nat) : Config := ⟨silence, wait, .moreThan 1 2, 1⟩

def act (t : Nat) (s : Ident) (pl : Payload) : Action := ⟨s, 0, 0, pl, none, t, s⟩
def create (t : Nat) (s : Ident) (c : Config) := act t s (.genesis c)
def add (t : Nat) (s x : Ident) := act t s (.add x)
def propose (t : Nat) (s : Ident) (id : Nat) (m : Mutation) : Action :=
  { act t s (.propose m) with p := id }
def approve (t : Nat) (s : Ident) (id : Nat) := act t s (.approve id)
def sign (t : Nat) (s : Ident) := act t s .present
def leave (t : Nat) (s : Ident) := act t s .leave
def data (t : Nat) (s : Ident) (d : Nat) := act t s (.app d)

def idOf (a : Action) : Digest := a.p
def yes : Judge := fun _ _ => true

/-- Offer `a` to the group when the server's clock says `now`. -/
def offer (skew : Nat) (judge : Judge) (now : Nat) (g : Group) (a : Action) : Option Group :=
  if groupOk skew (fun _ => true) judge now [] g a then some (g.step idOf skew a).group
  else none

/-- Run actions that must all be admitted, each on time. -/
def run (skew : Nat) (g : Option Group) (l : List Action) : Option Group :=
  l.foldl (fun g a => g.bind fun g => offer skew yes a.time g a) g

def founded (skew : Nat) (l : List Action) : Option Group := run skew (some Group.none) l

def accepted (skew : Nat) (g : Option Group) (a : Action) : Bool :=
  (run skew g [a]).isSome
/-- Refused by a group that exists. -/
def refused (skew : Nat) (g : Option Group) (a : Action) : Bool :=
  g.isSome && (run skew g [a]).isNone

def members (g : Option Group) := g.map (·.members)
def admins (g : Option Group) := g.map (·.admins)
def presentAdmins (g : Option Group) := g.map (·.presentAdmins)
/-- The deadline of each open proposal, oldest first. -/
def dues (g : Option Group) := g.map fun g => g.proposals.map (·.due)
def approvals (g : Option Group) := g.map fun g => g.proposals.map (·.approvals)
def config (g : Option Group) := g.map (·.config)
/-- What happened before the action `a` was judged. -/
def passed (skew : Nat) (g : Option Group) (a : Action) :=
  g.map fun g => (g.step idOf skew a).passed

/-! Founding two, three, four and five admins. -/

def two (c : Config) : List Action :=
  [create 0 alice c, add 0 alice bob, propose 0 alice 1 (.grant bob), approve 0 alice 1]
def three (c : Config) : List Action :=
  two c ++ [add 0 alice carol, propose 0 alice 2 (.grant carol), approve 0 bob 2]
def four (c : Config) : List Action :=
  three c ++ [add 0 alice dave, propose 0 alice 3 (.grant dave), approve 0 bob 3,
    approve 0 carol 3]
def five (c : Config) : List Action :=
  four c ++ [add 0 alice erin, propose 0 alice 4 (.grant erin), approve 0 bob 4,
    approve 0 carol 4]

/-- Silence 30, wait 7, skew 1. -/
abbrev month : Config := cfg 30 7

#guard admins (founded 1 (five month)) == some [erin, dave, carol, bob, alice]

/-! ### The lone admin back from holiday -/

/-- Alice is the only admin; Bob and Carol are members. -/
def lone : Option Group :=
  founded 1 [create 0 alice month, add 0 alice bob, add 0 alice carol]

-- While Alice is present nobody can be elected.
#guard refused 1 lone (propose 30 bob 5 (.elect bob))
-- She is away; Bob starts an election, which waits.
def away : Option Group := run 1 lone [propose 95 bob 5 (.elect bob), approve 95 bob 5]
#guard dues away == some [some 103]
-- Back before the deadline, her signature cancels it and she decides alone.
def home : Option Group := run 1 away [sign 100 alice]
#guard dues home == some []
#guard admins home == some [alice]
#guard members (run 1 home [propose 100 alice 6 (.remove bob), approve 100 alice 6])
  == some [carol, alice]
-- Back after the deadline, the decision stands: Bob is an admin, and so is she.
#guard admins (run 1 away [sign 104 alice]) == some [bob, alice]

/-! ### One of two admins dies -/

def pair₂ : Option Group := founded 1 (two month)

-- While Bob is present Alice cannot approve her own proposal.
#guard refused 1 (run 1 pair₂ [propose 20 alice 5 (.remove bob)]) (approve 20 alice 5)
-- Once he is silent she can, and it waits.
def removing : Option Group :=
  run 1 pair₂ [propose 31 alice 5 (.remove bob), approve 31 alice 5]
#guard dues removing == some [some 39]
#guard members (run 1 removing [sign 38 alice]) == some [bob, alice]
#guard members (run 1 removing [sign 39 alice]) == some [alice]
#guard admins (run 1 removing [sign 39 alice]) == some [alice]

/-! ### A waiting removal cancelled by a signature -/

def contested : Option Group :=
  run 1 pair₂ [propose 40 alice 5 (.remove bob), approve 40 alice 5]
#guard dues contested == some [some 48]
#guard dues (run 1 contested [sign 43 bob]) == some [none]
#guard members (run 1 contested [sign 43 bob, sign 60 alice]) == some [bob, alice]
-- After the deadline Bob is too late; his action is refused and not recorded,
-- and the next recorded action settles the removal.
#guard refused 1 contested (sign 48 bob)
#guard members (run 1 contested [sign 49 alice]) == some [alice]

/-! ### One of three, and one of four, admins dies -/

-- Three: the dead one has no say, so the other admin's approval is enough.
def three₁ : Option Group :=
  run 1 (founded 1 (three month))
    [propose 31 alice 5 (.remove carol), approve 32 bob 5]
#guard dues three₁ == some []
#guard admins three₁ == some [bob, alice]

-- Four: one approval of the three living is not enough, two are a majority of
-- all and take effect at once.
def four₁ : Option Group :=
  run 1 (founded 1 (four month))
    [sign 31 carol, propose 31 alice 5 (.remove dave), approve 31 bob 5]
#guard dues four₁ == some [none]
#guard admins (run 1 four₁ [approve 32 carol 5]) == some [carol, bob, alice]

/-! ### The only admin dies -/

def vacant : Option Group :=
  run 1 lone [propose 31 bob 5 (.elect bob), approve 32 carol 5]
#guard dues vacant == some [some 40]
#guard presentAdmins vacant == some []
def elected : Option Group := run 1 vacant [sign 40 bob]
#guard admins elected == some [bob, alice]
#guard presentAdmins elected == some [bob]
-- The new admin removes the silent one by the ordinary rule.
def buried : Option Group :=
  run 1 elected [propose 40 bob 6 (.remove alice), approve 40 bob 6, sign 48 bob]
#guard members buried == some [carol, bob]
#guard admins buried == some [bob]
-- With every other member silent too, Bob does it all alone.
#guard admins (run 1 lone [propose 31 bob 5 (.elect bob), approve 31 bob 5, sign 39 bob])
  == some [bob, alice]

/-! ### Settings changed by vote -/

def trio : Option Group := founded 1 (three month)

def shorter : Option Group :=
  run 1 trio [propose 1 alice 5 (.configure (cfg 10 3)), approve 1 bob 5]
-- One approval of three is not a majority.
#guard config shorter == some month
-- Two are, and it takes effect at once.
#guard config (run 1 shorter [approve 1 carol 5]) == some (cfg 10 3)
-- Through silence it waits, under the old wait.
def silently : Option Group :=
  run 1 trio [propose 31 alice 5 (.configure (cfg 30 2)), approve 31 bob 5]
#guard dues silently == some [some 39]
#guard config (run 1 silently [sign 38 alice]) == some month
#guard config (run 1 silently [sign 39 alice]) == some (cfg 30 2)
-- Invalid parameters are refused, at creation and by vote.
#guard refused 1 (some Group.none) (create 0 alice (cfg 30 1))
#guard refused 1 (some Group.none) (create 0 alice (cfg 1 7))
#guard refused 1 (some Group.none) (create 0 alice ⟨30, 7, .atLeast 0 1, 1⟩)
#guard refused 1 trio (propose 1 alice 5 (.configure (cfg 1 7)))

/-! ### The application's refusal, the last admin, and fresh times -/

def picky : Judge := fun _ a => a.payload != .app 13
def never : Judge := fun _ _ => false

#guard (lone.bind fun g => offer 1 picky 1 g (data 1 bob 7)).isSome
#guard (lone.bind fun g => offer 1 picky 1 g (data 1 bob 13)).isNone
-- The application is never asked about members.
#guard (lone.bind fun g => offer 1 never 1 g (leave 1 bob)).isSome
-- The last admin cannot leave other members behind.
#guard refused 1 lone (leave 1 alice)
-- A time ahead of the server's clock, older than the skew, or before the
-- group's last action is refused.
#guard (lone.bind fun g => offer 1 yes 4 g (sign 5 bob)).isNone
#guard (lone.bind fun g => offer 1 yes 7 g (sign 5 bob)).isNone
#guard (lone.bind fun g => offer 1 yes 6 g (sign 5 bob)).isSome
#guard refused 1 (run 1 lone [sign 9 bob]) (sign 8 carol)

/-! ### Any admin's signature cancels an election, a leave included -/

/-- Alice and Bob are admins, Carol a member. Both admins are silent and
    Carol elects herself. -/
def electing : Option Group :=
  run 1 (founded 1 (two month ++ [add 0 alice carol]))
    [propose 31 carol 5 (.elect carol), approve 31 carol 5]

#guard dues electing == some [some 39]
#guard dues (run 1 electing [leave 32 alice]) == some []
#guard admins (run 1 electing [leave 32 alice, sign 39 carol]) == some [bob]

/-! ### An approval does not come back with its signer -/

/-- Three admins and a member. Bob approves removing Dave, which Carol has
    not approved. -/
def approved : Option Group :=
  run 1 (founded 1 (three month ++ [add 0 alice dave]))
    [propose 1 alice 5 (.remove dave), approve 1 bob 5]

#guard approvals approved == some [[bob]]
-- Bob leaves.
#guard approvals (run 1 approved [leave 2 bob]) == some [[]]
-- Bob loses the admin role.
#guard approvals (run 1 approved [propose 2 alice 6 (.revoke bob),
  approve 2 carol 6]) == some [[]]

/-! ## The cases of the design audit -/

/-! ### A removal already waiting: the declared limit

Alice, Bob and Carol are admins; Dave and Erin are members. Alice proposes
removing Dave and Bob approves while Carol is silent. Then all three admins
are lost. -/

def doomed : Option Group :=
  run 1 (founded 1 (three (cfg 10 5) ++ [add 0 alice dave, add 0 alice erin]))
    [propose 11 alice 5 (.remove dave), approve 12 bob 5]
#guard dues doomed == some [some 18]
-- Signing does not stop it, and after the deadline Dave cannot act any more.
#guard dues (run 1 doomed [sign 13 dave]) == some [some 18]
#guard refused 1 doomed (sign 18 dave)
#guard refused 1 doomed (propose 100 dave 6 (.elect dave))
-- Any other member rescues the group.
#guard admins (run 1 doomed [propose 23 erin 6 (.elect erin), approve 23 erin 6,
  sign 29 erin]) == some [erin, carol, bob, alice]

/-! ### A silent member's approval is dropped

Alice, Bob and Carol are admins. Carol approves her own removal, which no one
else does, and goes silent. Back, she is not under it. -/

def stale : Option Group :=
  run 300 (founded 300 (three (cfg 600 301)))
    [propose 0 alice 5 (.remove carol), approve 0 carol 5, sign 500 alice, sign 500 bob]
#guard approvals stale == some [[carol]]
#guard approvals (run 300 stale [leave 602 bob]) == some [[]]
#guard members (run 300 stale [leave 602 bob, sign 603 carol]) == some [carol, alice]
#guard presentAdmins (run 300 stale [leave 602 bob, sign 603 carol])
  == some [carol, alice]

/-! ### The whole wait after the group can see it

A signed time may be `skew` behind the server's clock. -/

def duo : Option Group := founded 300 (two (cfg 600 301))

-- An old time is refused.
#guard (duo.bind fun g => offer 300 yes 1000 g (propose 11 alice 5 (.remove bob))).isNone
-- Stamped 700 and submitted at 1000, the removal is due no earlier than 1301.
def late : Option Group :=
  [sign 700 alice, propose 700 alice 5 (.remove bob), approve 700 alice 5].foldl
    (fun g a => g.bind fun g => offer 300 yes 1000 g a) duo
#guard dues late == some [some 1301]
#guard members (run 300 late [sign 1001 alice]) == some [bob, alice]
#guard dues (run 300 late [sign 1001 alice, sign 1002 bob]) == some [none]
#guard members (run 300 late [sign 1001 alice, sign 1300 alice]) == some [bob, alice]
#guard members (run 300 late [sign 1001 alice, sign 1301 alice]) == some [alice]

/-! ### Silent votes do not beat the present ones

Five admins and Frank, a plain member. Two approve removing him and go silent;
their approvals are dropped. -/

def fading : Option Group :=
  run 1 (founded 1 (five (cfg 10 5) ++ [add 0 alice frank]))
    [propose 0 alice 5 (.remove frank), approve 0 bob 5, approve 0 carol 5,
     sign 10 alice, sign 10 dave, sign 10 erin, approve 11 erin 5]
#guard approvals fading == some [[erin]]
#guard dues fading == some [none]
#guard members fading == some [frank, erin, dave, carol, bob, alice]

/-! ### Settings never bring a silent member back -/

def lengthened : Option Group :=
  run 1 (founded 1 (three (cfg 10 5) ++ [add 0 alice dave]))
    [propose 11 alice 5 (.configure (cfg 100 5)), approve 12 alice 5, sign 18 alice]
#guard config lengthened == some (cfg 100 5)
#guard presentAdmins lengthened == some [alice]
#guard admins (run 1 lengthened [propose 19 alice 6 (.grant dave), approve 19 alice 6,
  sign 25 alice]) == some [dave, carol, bob, alice]

/-! ### A deadline is fixed when the wait starts -/

def twice : Option Group :=
  run 0 (founded 0 (two (cfg 10 10)))
    [propose 11 alice 5 (.configure (cfg 10 1)), approve 12 alice 5,
     propose 13 alice 6 (.configure ⟨10, 1, .atLeast 2 3, 1⟩), approve 14 alice 6]
#guard dues twice == some [some 22, some 24]
#guard dues (run 0 twice [sign 22 alice]) == some [some 24]
#guard config (run 0 twice [sign 22 alice, sign 23 alice]) == some (cfg 10 1)
#guard config (run 0 twice [sign 22 alice, sign 23 alice, sign 24 alice])
  == some ⟨10, 1, .atLeast 2 3, 1⟩

/-! ### The version of the rules is voted, and does not go back -/

def newer : Option Group :=
  run 0 (founded 0 [create 0 alice (cfg 10 10)])
    [propose 1 alice 5 (.configure { cfg 10 10 with rules := 2 }), approve 2 alice 5]
#guard (config newer).map (·.rules) == some 2
#guard refused 0 newer (propose 3 alice 6 (.configure (cfg 10 1)))
#guard !refused 0 newer (propose 3 alice 6 (.configure { cfg 10 1 with rules := 2 }))

/-! ### The application decides at the instant, whoever signs next -/

/-- Three admins seen at 0; Alice casts a vote of the application at 5. -/
def voting : Option Group := run 1 (founded 1 (three (cfg 10 5))) [data 5 alice 1]

def all₃ : List Ident := [carol, bob, alice]
def rule : ThresholdRule := .moreThan 1 2

-- Bob signs at 12: first Carol and Bob fell silent at 11, then he came back.
#guard passed 1 voting (sign 12 bob) == some
  [⟨11, .wentSilent [carol, bob], ⟨all₃, all₃, all₃⟩, ⟨all₃, all₃, [alice]⟩, rule⟩,
   ⟨12, .cameBack bob, ⟨all₃, all₃, [alice]⟩, ⟨all₃, all₃, [bob, alice]⟩, rule⟩]

-- Those who fall silent at the same instant fall together: no view in which
-- only one of them is left.
def quiet : Option Group :=
  run 300 (founded 300 (three (cfg 600 301) ++ [add 0 alice dave])) [sign 300 dave]
def all₄ : List Ident := [dave, carol, bob, alice]

#guard passed 300 quiet (sign 602 dave) == some
  [⟨601, .wentSilent [carol, bob, alice], ⟨all₄, all₃, all₄⟩, ⟨all₄, all₃, [dave]⟩, rule⟩]

-- A change of the threshold is told to the application when it takes effect,
-- although nobody joined, left or changed role.
def lower : Config := ⟨600, 301, .atLeast 1 2, 1⟩

def retuned : Option Group :=
  run 300 (founded 300 (three (cfg 600 301)))
    [data 500 alice 1, sign 500 bob, propose 602 alice 5 (.configure lower),
     approve 603 bob 5, sign 900 alice, sign 900 bob]
#guard dues retuned == some [some 1204]
#guard passed 300 retuned (sign 1205 carol) == some
  [⟨1204, .configured, ⟨all₃, all₃, [bob, alice]⟩, ⟨all₃, all₃, [bob, alice]⟩, .atLeast 1 2⟩,
   ⟨1205, .cameBack carol, ⟨all₃, all₃, [bob, alice]⟩, ⟨all₃, all₃, all₃⟩, .atLeast 1 2⟩]

/-! ### A proposal is judged against the admins of the moment

Seven admins and Frank, a plain member; Erin, Gina and Hank are silent. Alice
and Bob approve removing Frank, one of the four present, so nothing waits. Then
the revocations of Erin, Gina, Hank, Carol and Dave start to wait. When they
pass, the admins are Bob and Alice, one approval is a majority of all of them,
and Frank is removed at the same instant. -/

def seven (c : Config) : List Action :=
  five c ++
    [add 0 alice gina, propose 0 alice 6 (.grant gina), approve 0 bob 6,
     approve 0 carol 6, approve 0 dave 6,
     add 0 alice hank, propose 0 alice 7 (.grant hank), approve 0 bob 7,
     approve 0 carol 7, approve 0 dave 7]

def shrinking : Option Group :=
  run 1 (founded 1 (seven month ++ [add 0 alice frank]))
    [sign 25 alice, sign 25 bob, sign 25 carol, sign 25 dave,
     propose 31 alice 10 (.remove frank), approve 31 bob 10,
     propose 31 alice 11 (.revoke erin), approve 31 bob 11, approve 31 carol 11,
     propose 31 alice 12 (.revoke gina), approve 31 bob 12, approve 31 carol 12,
     propose 31 alice 13 (.revoke hank), approve 31 bob 13, approve 31 carol 13,
     propose 31 alice 14 (.revoke carol), approve 31 bob 14, approve 31 dave 14,
     propose 31 alice 15 (.revoke dave), approve 31 bob 15, approve 31 carol 15]

#guard dues shrinking ==
  some [none, some 39, some 39, some 39, some 39, some 39]
-- Frank is under no waiting removal, and signing does not stop it.
#guard members (run 1 shrinking [sign 32 frank, sign 38 frank])
  == some [frank, hank, gina, erin, dave, carol, bob, alice]
#guard members (run 1 shrinking [sign 39 alice])
  == some [hank, gina, erin, dave, carol, bob, alice]
#guard admins (run 1 shrinking [sign 39 alice]) == some [bob, alice]
#guard refused 1 shrinking (sign 39 frank)

/-! ## The admin concerned has no say

Alice, Bob and Carol are admins, Dave a member. Alice proposes removing
Carol. -/

def against : Option Group :=
  run 1 (founded 1 (three month ++ [add 0 alice dave]))
    [propose 1 alice 5 (.remove carol)]

-- Bob's approval is enough.
#guard admins (run 1 against [approve 1 bob 5]) == some [bob, alice]
#guard members (run 1 against [approve 1 bob 5]) == some [dave, bob, alice]
-- Carol may approve; it is not counted.
#guard approvals (run 1 against [approve 1 carol 5]) == some [[carol]]
#guard admins (run 1 against [approve 1 carol 5]) == some [carol, bob, alice]
#guard admins (run 1 against [approve 1 carol 5, approve 1 bob 5])
  == some [bob, alice]
-- Alice cannot approve her own proposal while another admin is present.
#guard refused 1 against (approve 1 alice 5)
-- The end of an admin role is decided the same way.
#guard admins (run 1 trio [propose 1 alice 5 (.revoke carol), approve 1 bob 5])
  == some [bob, alice]
-- A member who is not an admin still takes two of the three.
#guard members (run 1 (founded 1 (three month ++ [add 0 alice dave]))
    [propose 1 alice 5 (.remove dave), approve 1 bob 5])
  == some [dave, carol, bob, alice]

/-! ### Four and five admins -/

-- Four: a majority of the three others.
def fourAgainst : Option Group :=
  run 1 (founded 1 (four month))
    [propose 1 alice 5 (.remove dave), approve 1 bob 5]
#guard admins fourAgainst == some [dave, carol, bob, alice]
#guard admins (run 1 fourAgainst [approve 1 dave 5])
  == some [dave, carol, bob, alice]
#guard admins (run 1 fourAgainst [approve 1 carol 5]) == some [carol, bob, alice]

-- Five: a majority of the four others, two.
def fiveAgainst : Option Group :=
  run 1 (founded 1 (five month))
    [propose 1 alice 5 (.remove erin), approve 1 bob 5]
#guard admins fiveAgainst == some [erin, dave, carol, bob, alice]
#guard admins (run 1 fiveAgainst [approve 1 carol 5])
  == some [dave, carol, bob, alice]

/-! ### Three admins become two while a removal is open

With two, both have a say again, and an approval already given counts. -/

def consented : Option Group :=
  run 1 trio [propose 1 alice 5 (.remove carol), approve 1 carol 5]
#guard members (run 1 consented [leave 2 bob]) == some [alice]

def unanswered : Option Group :=
  run 1 trio [propose 1 alice 5 (.remove carol), leave 2 bob]
#guard dues unanswered == some [none]
#guard members unanswered == some [carol, alice]
#guard members (run 1 unanswered [approve 3 carol 5]) == some [alice]

/-! ### One of three admins is silent -/

def silentBob : Option Group :=
  run 1 trio [sign 25 alice, sign 25 carol, propose 31 alice 5 (.remove carol)]
-- Carol counts as present, so Alice cannot remove her alone.
#guard refused 1 silentBob (approve 31 alice 5)
-- Bob comes back and approves.
#guard admins (run 1 silentBob [approve 40 bob 5]) == some [bob, alice]

-- With Carol silent too, Alice is alone: she approves, and it waits.
def alone : Option Group :=
  run 1 trio [propose 31 alice 5 (.remove carol), approve 31 alice 5]
#guard dues alone == some [some 39]
#guard admins (run 1 alone [sign 39 alice]) == some [bob, alice]
#guard dues (run 1 alone [sign 33 carol]) == some [none]
#guard dues (run 1 alone [sign 33 bob]) == some [none]

/-! ### An admin ending their own role -/

-- They have no say either: somebody else approves.
#guard admins (run 1 trio [propose 1 alice 5 (.revoke alice), approve 1 bob 5])
  == some [carol, bob]
-- Alone they cannot; they can still leave the group.
def stepping : Option Group :=
  run 1 trio [propose 31 alice 5 (.revoke alice), approve 31 alice 5]
#guard dues stepping == some [none]
#guard admins (run 1 stepping [leave 32 alice]) == some [carol, bob]

/-! ### The wait starts with the silence, with nobody signing -/

/-- The group as it reads at time `t`, with nothing more recorded. -/
def read (g : Option Group) (t : Nat) : Option Group := g.map fun g => (advance 1 g t).1

/-- Four admins. Alice proposes new settings and Bob approves on day 20; Carol
    and Dave were last heard on day 0. -/
def idle : Option Group :=
  run 1 (founded 1 (four month))
    [sign 20 alice, sign 20 bob, propose 20 alice 5 (.configure (cfg 30 9)),
      approve 20 bob 5]

#guard dues idle == some [none]
#guard dues (read idle 30) == some [none]
-- They are silent on day 31, and the wait starts there: 31 + 1 + 7.
#guard dues (read idle 31) == some [some 39]
#guard config (read idle 38) == some month
#guard config (read idle 39) == some (cfg 30 9)
#guard dues (read (read idle 35) 38) == dues (read idle 38)
-- Carol signs during the wait: no majority of those present, and no deadline.
#guard dues (run 1 idle [sign 38 carol]) == some [none]
-- After the deadline it is too late.
#guard config (run 1 idle [sign 39 carol]) == some (cfg 30 9)
-- A later signature does not move the deadline.
#guard dues (run 1 idle [sign 34 alice]) == some [some 39]

/-- Alice, the only admin, is silent from day 31; Dave and Erin from day 36.
    Bob's election has one approval, which is a majority of those present only
    once Dave and Erin are silent. -/
def waiting : Option Group :=
  run 1 (founded 1 [create 0 alice month, add 0 alice bob, add 0 alice carol,
      add 0 alice dave, add 0 alice erin])
    [sign 5 dave, sign 5 erin, sign 20 bob, sign 20 carol,
      propose 31 bob 5 (.elect bob), approve 31 carol 5]

#guard dues (read waiting 35) == some [none]
#guard dues (read waiting 36) == some [some 44]
#guard admins (read waiting 44) == some [bob, alice]

end Scenario

end KelGroups.Sovereign
