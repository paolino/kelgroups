/-
  KelGroups.Sovereign.Membership — the group derived from a chain by replaying
  its actions: members, admins, presence, open proposals, and the rules that
  decide when a change takes effect.

  A group is computed only when an action is recorded. The action's time first
  runs the group forward through every instant at which someone went silent or
  a deadline fell, in order; then the signer is present and the action has its
  effect; then every open proposal is judged.
-/
import KelGroups.Sovereign.Types

namespace KelGroups.Sovereign

open KERI.Crypto

/-- Members and admins of a group. -/
structure Roster where
  members : List Ident
  admins : List Ident
  deriving DecidableEq, Repr

/-- A change waiting for approvals. `due` is the instant it takes effect if
    nothing stops it: fixed when the wait starts, as that action's time plus
    the wait then in force. -/
structure Proposal where
  id : Digest
  proposer : Ident
  mutation : Mutation
  approvals : List Ident
  due : Option Nat
  deriving DecidableEq, Repr

/-- The replayed state of a group. -/
structure Group where
  members : List Ident
  admins : List Ident
  /-- Time of each identity's last sign of presence. -/
  seen : Ident → Nat
  /-- Who is present. A member who went silent stays silent until they act. -/
  here : Ident → Bool
  config : Config
  /-- Open proposals, oldest first. -/
  proposals : List Proposal
  /-- Time of the last recorded action. -/
  last : Nat
  /-- Where its admins have it, and the server's key they accept. -/
  place : Site
  /-- Who has said that the group comes to which place, since the last action
      that was anything else. -/
  coming : List (Ident × Site)

/-- The state before a genesis. Its parameters are placeholders: no action but
    a genesis is admitted on it, and a genesis brings its own. -/
def Group.none : Group :=
  ⟨[], [], fun _ => 0, fun _ => false, ⟨0, 0, .atLeast 0 0, 0⟩, [], 0, ⟨Option.none, 0⟩, []⟩

/-- Members and admins of a group. -/
def Group.roster (g : Group) : Roster := ⟨g.members, g.admins⟩

/-- Point update of a function. -/
def upd {β : Type} (f : Nat → β) (i : Nat) (v : β) : Nat → β :=
  fun j => if j = i then v else f j

/-- `x` gives a sign of presence at time `t`. -/
def Group.see (g : Group) (x : Ident) (t : Nat) : Group :=
  { g with seen := upd g.seen x t, here := upd g.here x true }

/-! ## What the application sees -/

/-- What a group shows its application: members, admins by status, and the
    members present. -/
structure View where
  members : List Ident
  admins : List Ident
  present : List Ident
  deriving DecidableEq, Repr

def Group.presentAdmins (g : Group) : List Ident := g.admins.filter g.here

def Group.presentMembers (g : Group) : List Ident := g.members.filter g.here

def Group.view (g : Group) : View := ⟨g.members, g.admins, g.presentMembers⟩

/-- The admins present in a view: who votes. -/
def View.presentAdmins (v : View) : List Ident := v.admins.filter v.present.contains

/-- One change to one member, or to the settings of the group. -/
inductive Change where
  | added (x : Ident)
  | removed (x : Ident)
  | granted (x : Ident)
  | revoked (x : Ident)
  /-- Everyone who went silent at the same instant. -/
  | wentSilent (who : List Ident)
  | cameBack (x : Ident)
  | configured
  deriving DecidableEq, Repr

/-- A change, when it happened, the group just before and just after it, and
    the vote threshold in force after it. -/
structure Happening where
  time : Nat
  change : Change
  before : View
  after : View
  threshold : ThresholdRule
  deriving DecidableEq, Repr

/-- The happening that takes `g` to `g'`. -/
def happening (t : Nat) (c : Change) (g g' : Group) : Happening :=
  ⟨t, c, g.view, g'.view, g'.config.threshold⟩

/-! ## Majorities -/

def majority (n : Nat) : Nat := (n + 1) / 2

/-- Approvals of `p` among the voters `B`. The proposer's own counts only when
    `own` holds. -/
def counted (B : List Ident) (p : Proposal) (own : Bool) : Nat :=
  (B.filter fun x => p.approvals.contains x && (x != p.proposer || own)).length

/-- Those of `B` who have a say on `m`. With three or more admins, the admin a
    removal or a revocation is about has none. -/
def Group.withSay (g : Group) (m : Mutation) (B : List Ident) : List Ident :=
  match m with
  | .remove x | .revoke x => if 3 ≤ g.admins.length then B.filter (· != x) else B
  | _ => B

/-- Present admins approve it by a majority of ALL admins, both counted among
    those with a say. A proposer who is the only admin approves alone. An
    election never passes this way. -/
def passesFull (g : Group) (p : Proposal) : Bool :=
  !p.mutation.isElect && !(g.withSay p.mutation g.admins).isEmpty &&
    decide (majority (g.withSay p.mutation g.admins).length ≤
      counted (g.withSay p.mutation g.presentAdmins) p
        (g.admins.all (· == p.proposer)))

/-- A majority of a non-empty set of voters. The proposer's own approval counts
    only when `own` holds. -/
def reaches (B : List Ident) (own : Bool) (p : Proposal) : Bool :=
  !B.isEmpty && decide (majority B.length ≤ counted B p own)

/-- Passes among those present: the admins with a say, or, for an election, the
    members while no admin is present. The proposer approves alone only when
    nobody else is present, the admin concerned included. -/
def passesPresent (g : Group) (p : Proposal) : Bool :=
  if p.mutation.isElect then
    g.presentAdmins.isEmpty &&
      reaches g.presentMembers (g.presentMembers.all (· == p.proposer)) p
  else
    reaches (g.withSay p.mutation g.presentAdmins)
      (g.presentAdmins.all (· == p.proposer)) p

/-! ## Changes -/

/-- Last-admin guard: the roster has no members, or has an admin. -/
def guardOk (r : Roster) : Bool :=
  r.members.isEmpty || !r.admins.isEmpty

/-- The effect of an enacted change at time `t`. A new admin starts present. -/
def Mutation.apply (g : Group) (t : Nat) : Mutation → Group
  | .remove x =>
    { g with members := g.members.filter (· != x), admins := g.admins.filter (· != x) }
  | .grant x => { g.see x t with admins := x :: g.admins }
  | .revoke x => { g with admins := g.admins.filter (· != x) }
  | .configure c => { g with config := c }
  | .elect x => { g.see x t with admins := x :: g.admins }
  | .move a k => { g with place := ⟨some a, k⟩ }
  | .accept k => { g with place := { g.place with key := k } }

/-- What an enacted change is to the application. -/
def Mutation.change : Mutation → Change
  | .remove x => .removed x
  | .grant x => .granted x
  | .revoke x => .revoked x
  | .configure _ => .configured
  | .elect x => .granted x
  | .move _ _ => .configured
  | .accept _ => .configured

/-- Whether the change makes sense on `g`: checked when it is proposed and
    again when it takes effect. -/
def Mutation.validAt (g : Group) (m : Mutation) : Bool :=
  (match m with
    | .remove x => g.members.contains x
    | .grant x => g.members.contains x && !g.admins.contains x
    | .revoke x => g.admins.contains x
    | .configure c => decide (g.config.rules ≤ c.rules)
    | .elect x =>
      g.members.contains x && !g.admins.contains x && g.here x &&
        g.presentAdmins.isEmpty
    | .move a _ => g.place.address != some a
    | .accept k => g.place.key != k) &&
  guardOk (m.apply g 0).roster

/-- New parameters must be valid. Checked once, when proposed. -/
def Mutation.configOk (skew : Nat) : Mutation → Bool
  | .configure c => c.valid skew
  | _ => true

/-- A proposal stays open while its proposer keeps the standing to propose it:
    an admin, or a member for an election; and no election survives an admin
    being present. -/
def keeps (g : Group) (p : Proposal) : Bool :=
  if p.mutation.isElect then
    g.members.contains p.proposer && g.presentAdmins.isEmpty
  else g.admins.contains p.proposer

/-- Drop the proposals that lost their standing, and the approvals of whoever
    may no longer vote on them: an approval does not come back with a signer
    who left, was removed or lost the admin role. -/
def cleanup (g : Group) : Group :=
  let voters (p : Proposal) := if p.mutation.isElect then g.members else g.admins
  let forget (p : Proposal) :=
    { p with approvals := p.approvals.filter (voters p).contains }
  { g with proposals := (g.proposals.filter (keeps g)).map forget }

/-! ## Going silent -/

/-- `who` go silent together at time `t`, and their approvals are dropped. -/
def hush (g : Group) (t : Nat) (who : List Ident) : Group × List Happening :=
  if who.isEmpty then (g, [])
  else
    let g' := { g with
      here := fun x => g.here x && !who.contains x
      proposals := g.proposals.map fun p =>
        { p with approvals := p.approvals.filter (!who.contains ·) } }
    (g', [happening t (.wentSilent who) g g'])

/-- Members whose period has already ended at `t` go silent now. Only a change
    of settings makes this happen at once. -/
def lapse (g : Group) (t : Nat) : Group × List Happening :=
  hush g t (g.presentMembers.filter fun x => decide (g.seen x + g.config.silence < t))

/-! ## Taking effect -/

/-- Take `p` off the open proposals at time `t`, apply its change if it is
    still valid, drop the proposals that lost their standing with it, and
    silence whoever new settings leave behind. -/
def enact (g : Group) (t : Nat) (p : Proposal) : Group × List Happening :=
  let g₀ := { g with proposals := g.proposals.filter (·.id != p.id) }
  if p.mutation.validAt g₀ then
    let g₁ := p.mutation.apply g₀ t
    let r := lapse (cleanup g₁) t
    (r.1, happening t p.mutation.change g₀ g₁ :: r.2)
  else (g₀, [])

/-- Enact, one at a time, the proposals a majority of all admins approved.
    `fuel` is at least the number of open proposals. -/
def enactFull (t : Nat) : Nat → Group × List Happening → Group × List Happening
  | 0, acc => acc
  | fuel + 1, acc =>
    match acc.1.proposals.find? (passesFull acc.1) with
    | Option.none => acc
    | some p =>
      let r := enact acc.1 t p
      enactFull t fuel (r.1, acc.2 ++ r.2)

/-! ## Time passing -/

/-- Something that happens by itself. -/
inductive Tick where
  | silence (who : List Ident)
  | deadline (p : Proposal)

/-- The first of the entries with the smallest instant. -/
def earliest {α : Type} : List (Nat × α) → Option (Nat × α)
  | [] => Option.none
  | x :: xs =>
    match earliest xs with
    | Option.none => some x
    | some y => if y.1 < x.1 then some y else some x

/-- Present members whose silence period ends by `t`, with the instant. A
    period that already ended ends at `now`. -/
def silences (g : Group) (now t : Nat) : List (Nat × Ident) :=
  g.presentMembers.filterMap fun x =>
    let i := max now (g.seen x + g.config.silence + 1)
    if i ≤ t then some (i, x) else Option.none

/-- Waits that end by `t`, oldest proposal first. -/
def deadlines (g : Group) (now t : Nat) : List (Nat × Proposal) :=
  g.proposals.filterMap fun p =>
    p.due.bind fun d => if max now d ≤ t then some (max now d, p) else Option.none

/-- The next thing to happen by itself up to `t`; at equal instants silence
    comes before a deadline. -/
def nextTick (g : Group) (now t : Nat) : Option (Nat × Tick) :=
  let ss := silences g now t
  let quiet := (earliest ss).map fun s =>
    (s.1, Tick.silence ((ss.filter (·.1 == s.1)).map (·.2)))
  match quiet, earliest (deadlines g now t) with
  | some s, some d => if d.1 < s.1 then some (d.1, .deadline d.2) else some s
  | some s, Option.none => some s
  | Option.none, some d => some (d.1, .deadline d.2)
  | Option.none, Option.none => Option.none

/-- A deadline enacts its proposal, and with it whatever that leaves approved
    by a majority of all admins. -/
def tick (g : Group) (i : Nat) : Tick → Group × List Happening
  | .silence who => hush g i who
  | .deadline p =>
    let r := enact g i p
    enactFull i r.1.proposals.length r

def advanceFrom (t : Nat) : Nat → Nat → Group → Group × List Happening
  | 0, _, g => (g, [])
  | fuel + 1, now, g =>
    match nextTick g now t with
    | Option.none => (g, [])
    | some (i, k) =>
      let r := tick g i k
      let s := advanceFrom t fuel i r.1
      (s.1, r.2 ++ s.2)

/-- Run the group forward to `t`. Each instant silences a present member or
    closes an open proposal, so the fuel is never exhausted. -/
def advance (g : Group) (t : Nat) : Group × List Happening :=
  advanceFrom t ((g.proposals.length + 1) * (g.members.length + 1)) g.last g

/-! ## Judging after an action -/

/-- Start the wait of a proposal that passes among those present, keep its
    deadline, or stop it. A signed time can be `skew` behind the server's
    clock, so the wait is that much longer. -/
def mark (skew : Nat) (g : Group) (t : Nat) (p : Proposal) : Proposal :=
  { p with due :=
      if passesPresent g p then some (p.due.getD (t + skew + g.config.wait))
      else Option.none }

/-- Judge every open proposal after an action recorded at `t`. -/
def judge (skew : Nat) (g : Group) (t : Nat) : Group × List Happening :=
  let r := enactFull t g.proposals.length (cleanup g, [])
  ({ r.1 with proposals := r.1.proposals.map (mark skew r.1 t) }, r.2)

/-! ## One action -/

/-- The direct effect of an action. `id` is the id a proposal opened by it
    gets. -/
def direct (id : Digest) (g : Group) (a : Action) : Group :=
  match a.payload with
  | .genesis c k =>
    { g with members := [a.signer], admins := [a.signer], config := c,
             place := ⟨Option.none, k⟩ }
  | .add x => { g.see x a.time with members := x :: g.members }
  | .leave =>
    { g with members := g.members.filter (· != a.signer),
             admins := g.admins.filter (· != a.signer) }
  | .propose m =>
    { g with proposals := g.proposals ++ [⟨id, a.signer, m, [], Option.none⟩] }
  | .approve i =>
    { g with proposals := g.proposals.map fun p =>
        if p.id == i then { p with approvals := p.approvals ++ [a.signer] } else p }
  | .withdraw i => { g with proposals := g.proposals.filter (·.id != i) }
  | .present => g
  | .app _ => g
  | .come _ _ => g
  | .vouch _ _ => g

/-- What the direct effect is to the application. -/
def directHappening (g g' : Group) (a : Action) : List Happening :=
  match a.payload with
  | .genesis _ _ => [happening a.time (.added a.signer) g g']
  | .add x => [happening a.time (.added x) g g']
  | .leave => [happening a.time (.removed a.signer) g g']
  | _ => []

/-! ## Coming to a place -/

/-- The admins of `g` among those who have said it comes to `site`. -/
def Group.saidBy (g : Group) (said : List (Ident × Site)) (site : Site) : List Ident :=
  g.admins.filter fun x => said.contains (x, site)

/-- More than half of all the admins, silent or not. Not `majority`, which is
    half when their number is even. -/
def Group.moreThanHalf (g : Group) (who : List Ident) : Bool :=
  decide (g.admins.length < 2 * who.length)

/-- The group as it arrives at `site`. The changes of place still open are
    gone. Every member counts as heard at `t`: a silence while no server took
    the group's actions is nobody's silence. No wait has started. -/
def Group.landed (g : Group) (t : Nat) (site : Site) : Group :=
  { g with
    seen := fun x => if g.members.contains x then t else g.seen x
    here := fun x => g.here x || g.members.contains x
    proposals := (g.proposals.filter (!·.mutation.isPlace)).map
      ({ · with due := Option.none })
    place := site
    coming := [] }

/-- Whether one more admin saying `site` makes more than half of all of them. -/
def Group.brings (g : Group) (x : Ident) (site : Site) : Bool :=
  g.moreThanHalf (g.saidBy (g.coming ++ [(x, site)]) site)

/-- One more admin says the group comes to `site`. Until more than half of all
    the admins have said it, time does not run, nothing else happens, and a
    coming is nobody's sign of presence. Then the group is there, and the
    questions still open are judged with everybody heard. -/
def Group.arrive (skew : Nat) (g : Group) (t : Nat) (x : Ident) (site : Site) :
    Group :=
  if g.brings x site then
    { (judge skew (g.landed t site) t).1 with last := t, coming := [] }
  else { g with coming := g.coming ++ [(x, site)], last := t }

/-- Whether `a` is the coming that brings the group over. -/
def Group.arrivesWith (g : Group) (a : Action) : Bool :=
  match a.payload with
  | .come to key => g.brings a.signer ⟨some to, key⟩
  | _ => false

/-- What arriving at `site` is to the application: the group is somewhere else,
    and whoever was silent is back. -/
def Group.arrivalHappenings (skew : Nat) (g g' : Group) (t : Nat) (site : Site) :
    List Happening × List Happening :=
  ((g.members.filter (!g.here ·)).map fun x => happening t (.cameBack x) g g',
    happening t .configured g g' :: (judge skew (g.landed t site) t).2)

/-- A recorded action: the group after it, what happened up to it, the view and
    threshold its data is judged on, and what it changed. -/
structure Stepped where
  group : Group
  /-- The instants that passed, then the signer coming back. -/
  passed : List Happening
  view : View
  threshold : ThresholdRule
  caused : List Happening

def Group.stepOn (idOf : Action → Digest) (skew : Nat) (g : Group) (a : Action) : Stepped :=
  let s := advance g a.time
  -- any admin's signature cancels an election, whatever it goes on to do
  let g₁ := cleanup (s.1.see a.signer a.time)
  let back :=
    if s.1.members.contains a.signer && !s.1.here a.signer then
      [happening a.time (.cameBack a.signer) s.1 g₁]
    else []
  let g₂ := direct (idOf a) g₁ a
  let j := judge skew g₂ a.time
  { group := { j.1 with last := a.time, coming := [] }
    passed := s.2 ++ back
    view := g₁.view
    threshold := g₁.config.threshold
    caused := directHappening g₁ g₂ a ++ j.2 }

def Group.step (idOf : Action → Digest) (skew : Nat) (g : Group) (a : Action) : Stepped :=
  match a.payload with
  | .come to key =>
    let g' := g.arrive skew a.time a.signer ⟨some to, key⟩
    let said := g.arrivalHappenings skew g' a.time ⟨some to, key⟩
    let arrives := g.brings a.signer ⟨some to, key⟩
    { group := g'
      passed := if arrives then said.1 else []
      view := g.view
      threshold := g.config.threshold
      caused := if arrives then said.2 else [] }
  | _ => g.stepOn idOf skew a

/-- The group of a chain: replay of its actions in admission order. -/
def replay (idOf : Action → Digest) (skew : Nat) (chain : List Action) : Group :=
  chain.foldl (fun g a => (g.step idOf skew a).group) Group.none

/-! ## The group rules of admission -/

/-- The rules for an action against the group run forward to its time, with
    the signer present. `ours x` says x's KEL is hosted and made for this group.
    Membership of the
    signer and the rules on time are `groupOk`'s. -/
def membershipOk (skew : Nat) (ours : Ident → Bool) (g : Group) (a : Action) : Bool :=
  match a.payload with
  | .genesis c _ => c.valid skew
  | .add x => g.admins.contains a.signer && !g.members.contains x && ours x
  | .propose m =>
    (m.isElect || g.admins.contains a.signer) && m.configOk skew && m.validAt g
  | .approve i =>
    match g.proposals.find? (·.id == i) with
    | Option.none => false
    | some p =>
      !p.approvals.contains a.signer &&
      if p.mutation.isElect then
        g.presentAdmins.isEmpty &&
          (a.signer != p.proposer || g.presentMembers == [a.signer])
      else
        g.admins.contains a.signer &&
          (a.signer != p.proposer || g.presentAdmins == [a.signer])
  -- open, and the signer's own: approvals already given do not matter
  | .withdraw i =>
    match g.proposals.find? (·.id == i) with
    | Option.none => false
    | some p => a.signer == p.proposer
  | .leave => guardOk (direct 0 g a).roster
  | .present => true
  -- an admin; whoever has the history can tell whether it is right
  | .vouch _ _ => g.admins.contains a.signer
  | .app _ => true
  -- an admin, once for each place, and for where the group already is too: its
  -- server may have broken down. Only a server that waits for the group takes it
  | .come to key =>
    g.admins.contains a.signer && !g.coming.contains (a.signer, ⟨some to, key⟩)

/-- The application's judge of its own data, given the group's chain and the
    action, and with the action the time it was signed at. -/
abbrev Judge := List Action → Action → Bool

/-- Ask the application about its own data, and about nothing else. -/
def appOk (judge : Judge) (chain : List Action) (a : Action) : Bool :=
  match a.payload with
  | .app _ => judge chain a
  | _ => true

/-- An action is fresh: not before the group's last, not after the server's
    clock `now`, and not more than `skew` older than it. -/
def fresh (skew now last t : Nat) : Bool :=
  decide (last ≤ t) && decide (t ≤ now) && decide (now ≤ t + skew)

/-- The group an action is judged on: as it is at the action's time, but for a
    coming, which is judged on the group as its last action left it. -/
def Group.judgedOn (g : Group) (a : Action) : Group :=
  if a.payload.isCome then g else (advance g a.time).1

/-- The group conditions of admission. -/
def groupOk (skew : Nat) (ours : Ident → Bool) (judge : Judge) (now : Nat)
    (chain : List Action) (g : Group) (a : Action) : Bool :=
  let s := g.judgedOn a
  fresh skew now g.last a.time &&
  (a.payload.isGenesis || s.members.contains a.signer) &&
  membershipOk skew ours (s.see a.signer a.time) a &&
  appOk judge chain a

end KelGroups.Sovereign
