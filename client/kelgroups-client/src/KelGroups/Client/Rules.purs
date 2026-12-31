-- | The rules of a group that never stalls, as a client needs them to
-- | replay a chain: the Lean model (`KelGroups.Sovereign`) and the
-- | server (`KelGroups.Group`), pure.
-- |
-- | A group is computed only when an action is recorded. The action's
-- | time first runs the group forward through every instant at which
-- | someone went silent or a deadline fell, in order (`advance`); then
-- | the signer is present and the action has its effect; then every open
-- | proposal is judged (`step`). `admit` checks an action before the step.
-- |
-- | Times are whole seconds of any size, as on the server. `skew` is how far behind the server's clock a
-- | signed time may be, which a deadline has to outlast; a chain is
-- | replayed with `clockSkew`. The server's clock itself is not checked
-- | here: a replayed history only has to not go back in time.
module KelGroups.Client.Rules
  ( ThresholdRule(..)
  , Config
  , Mutation(..)
  , Payload(..)
  , Roster(..)
  , Proposal
  , State
  , Coming
  , Move
  , clockSkew
  , emptyState
  , thresholdValid
  , configValid
  , presentAdmins
  , presentMembers
  , guardOk
  , advance
  , step
  , membershipOk
  , admit
  ) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (foldl, minimum)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isNothing)
import Data.Set (Set)
import Data.Set as Set
import JS.BigInt (BigInt)
import JS.BigInt as BigInt
import KelGroups.Client.Address (Address)
import KelGroups.Client.Kel (Digest, Prefix)
import KelGroups.Client.ServerKey (ServerKey, noServerKey)

-- | How many of `n` voters an application question needs.
data ThresholdRule
  = AtLeast BigInt BigInt
  | MoreThan BigInt BigInt

derive instance eqThresholdRule :: Eq ThresholdRule

instance showThresholdRule :: Show ThresholdRule where
  show = case _ of
    AtLeast n d -> "AtLeast " <> show n <> "/" <> show d
    MoreThan n d -> "MoreThan " <> show n <> "/" <> show d

-- | The parameters of a group, chosen at creation and changed by vote.
-- | `rulesVersion` is that of the application's rules, for the members'
-- | programs.
type Config =
  { silence :: BigInt
  , wait :: BigInt
  , threshold :: ThresholdRule
  , rulesVersion :: BigInt
  }

-- | A change that has to be voted. A group is moved to an address and to the
-- | key the server there signs with; `Accept` takes another key of the
-- | server it is on.
data Mutation
  = Remove Prefix
  | Grant Prefix
  | Revoke Prefix
  | Configure Config
  | Elect Prefix
  | MoveTo Address ServerKey
  | Accept ServerKey

derive instance eqMutation :: Eq Mutation

instance showMutation :: Show Mutation where
  show = case _ of
    Remove x -> "Remove " <> x
    Grant x -> "Grant " <> x
    Revoke x -> "Revoke " <> x
    Configure c -> "Configure " <> show c
    Elect x -> "Elect " <> x
    MoveTo a k -> "MoveTo " <> show a <> " " <> show k
    Accept k -> "Accept " <> show k

-- | Lean `Payload`. A proposal's id is the digest of the action that
-- | opens it. A genesis accepts the key of the server it is sent to.
data Payload
  = Genesis Config ServerKey
  | Add Prefix
  | Propose Mutation
  | Approve Digest
  -- | Take back the open proposal with this id: its proposer's alone to
  -- | sign.
  | Withdraw Digest
  | Leave
  | Present
  | App Json
  -- | The signer's word that the group comes to this address, with a server
  -- | that signs with this key. No proposal and no vote: the group is there
  -- | once more than half of all the admins have said it.
  | Come Address ServerKey
  -- | The signer has made the checkpoint of the action with this digest from
  -- | the history, and it has this print
  | Vouch String String

derive instance eqPayload :: Eq Payload

instance showPayload :: Show Payload where
  show = case _ of
    Genesis c k -> "Genesis " <> show c <> " " <> show k
    Add x -> "Add " <> x
    Propose m -> "Propose (" <> show m <> ")"
    Approve i -> "Approve " <> i
    Withdraw i -> "Withdraw " <> i
    Leave -> "Leave"
    Present -> "Present"
    App _ -> "App"
    Come a k -> "Come " <> show a <> " " <> show k
    Vouch d n -> "Vouch " <> show d <> " " <> show n

-- | Members and admins.
newtype Roster = Roster { members :: Array Prefix, admins :: Array Prefix }

derive instance eqRoster :: Eq Roster

instance showRoster :: Show Roster where
  show (Roster r) = "Roster " <> show r

-- | A change waiting for approvals; `due` is the instant it takes effect
-- | if nothing stops it.
type Proposal =
  { id :: Digest
  , proposer :: Prefix
  , mutation :: Mutation
  , approvals :: Array Prefix
  , due :: Maybe BigInt
  }

-- | The replayed state of a group. `place` is where the admins last moved
-- | it, none as long as it is where it was founded, and `acceptedKey` the
-- | key it takes its server's answers with.
type State =
  { roster :: Roster
  , seen :: Map Prefix BigInt
  , here :: Set Prefix
  , config :: Config
  , proposals :: Array Proposal
  , lastTime :: BigInt
  , place :: Maybe Address
  , acceptedKey :: ServerKey
  , coming :: Array Coming
  }

-- | One admin's word on where the group comes.
type Coming = { comer :: Prefix, to :: Address, key :: ServerKey }

-- | What an action is to the group.
type Move = { id :: Digest, signer :: Prefix, time :: BigInt, payload :: Payload }

-- | The seconds an action's signed time may be behind the server's clock;
-- | a deadline is `time + clockSkew + wait`.
clockSkew :: BigInt
clockSkew = BigInt.fromInt 300

-- | The state before a genesis, which brings its own parameters.
emptyState :: State
emptyState =
  { roster: Roster { members: [], admins: [] }
  , seen: Map.empty
  , here: Set.empty
  , config: { silence: zero, wait: zero, threshold: AtLeast zero zero, rulesVersion: zero }
  , proposals: []
  , lastTime: zero
  , place: Nothing
  , acceptedKey: noServerKey
  , coming: []
  }

-- | A rule asks for between 1 and `n` approvals for every positive `n`.
thresholdValid :: ThresholdRule -> Boolean
thresholdValid = case _ of
  AtLeast n d -> zero < n && n <= d
  MoreThan n d -> n < d

-- | Both periods exceed the clock skew `skew` and the threshold is valid.
configValid :: BigInt -> Config -> Boolean
configValid skew c =
  c.silence > skew && c.wait > skew && thresholdValid c.threshold

members :: State -> Array Prefix
members { roster: Roster r } = r.members

admins :: State -> Array Prefix
admins { roster: Roster r } = r.admins

-- | The admins present.
presentAdmins :: State -> Array Prefix
presentAdmins s = Array.filter (\x -> Set.member x s.here) (admins s)

-- | The members present.
presentMembers :: State -> Array Prefix
presentMembers s = Array.filter (\x -> Set.member x s.here) (members s)

see :: Prefix -> BigInt -> State -> State
see x t s = s { seen = Map.insert x t s.seen, here = Set.insert x s.here }

majority :: Int -> Int
majority n = (n + 1) / 2

-- | Approvals of `p` among the voters; the proposer's own counts only
-- | when `own` holds.
counted :: Array Prefix -> Proposal -> Boolean -> Int
counted voters p own =
  Array.length
    ( Array.filter
        (\x -> Array.elem x p.approvals && (x /= p.proposer || own))
        voters
    )

isElect :: Mutation -> Boolean
isElect = case _ of
  Elect _ -> true
  _ -> false

-- | Those of the voters who have a say on a change. With three or more
-- | admins, the admin a removal or a revocation is about has none.
withSay :: State -> Mutation -> Array Prefix -> Array Prefix
withSay s change voters = case change of
  Remove x -> others x
  Revoke x -> others x
  _ -> voters
  where
  others x
    | Array.length (admins s) >= 3 = Array.filter (_ /= x) voters
    | otherwise = voters

-- | Present admins approve it by a majority of all admins, both counted
-- | among those with a say.
passesFull :: State -> Proposal -> Boolean
passesFull s p =
  not (isElect p.mutation)
    && not (Array.null voters)
    && majority (Array.length voters)
      <= counted present p (Array.all (_ == p.proposer) as)
  where
  as = admins s
  voters = withSay s p.mutation as
  present = withSay s p.mutation (presentAdmins s)

-- | A majority of a non-empty set of voters; the proposer's own approval
-- | counts only when `own` holds.
reaches :: Array Prefix -> Boolean -> Proposal -> Boolean
reaches voters own p =
  not (Array.null voters)
    && majority (Array.length voters) <= counted voters p own

-- | Passes among those present: the admins with a say, or, for an
-- | election, the members while no admin is present. The proposer approves
-- | alone only when nobody else is present, the admin concerned included.
passesPresent :: State -> Proposal -> Boolean
passesPresent s p =
  if isElect p.mutation then
    Array.null present && reaches everyone (ownOnly everyone) p
  else
    reaches (withSay s p.mutation present) (ownOnly present) p
  where
  present = presentAdmins s
  everyone = presentMembers s
  ownOnly = Array.all (_ == p.proposer)

-- | No members, or an admin.
guardOk :: Roster -> Boolean
guardOk (Roster r) = Array.null r.members || not (Array.null r.admins)

without :: Prefix -> Roster -> Roster
without x (Roster r) = Roster
  { members: Array.filter (_ /= x) r.members
  , admins: Array.filter (_ /= x) r.admins
  }

applyMutation :: BigInt -> Mutation -> State -> State
applyMutation t m s = case m of
  Remove x -> s { roster = without x s.roster }
  Grant x -> promote x
  Revoke x ->
    let
      Roster r = s.roster
    in
      s { roster = Roster r { admins = Array.filter (_ /= x) r.admins } }
  Configure c -> s { config = c }
  Elect x -> promote x
  MoveTo a k -> s { place = Just a, acceptedKey = k }
  Accept k -> s { acceptedKey = k }
  where
  promote x =
    let
      Roster r = s.roster
    in
      see x t s { roster = Roster r { admins = Array.cons x r.admins } }

-- | Whether the change makes sense on the group, checked when it is
-- | proposed and again when it takes effect.
validAt :: State -> Mutation -> Either String Unit
validAt s m = do
  case m of
    Remove x -> member x
    Grant x -> member x *> notAdmin x
    Revoke x ->
      unless (Array.elem x (admins s)) $ Left "targetNotAdmin"
    Configure c ->
      when (c.rulesVersion < s.config.rulesVersion) $ Left "olderRules"
    Elect x -> do
      member x
      notAdmin x
      unless (Set.member x s.here) $ Left "candidateSilent"
      unless (Array.null (presentAdmins s)) $ Left "adminPresent"
    MoveTo a _ -> when (s.place == Just a) $ Left "alreadyThere"
    Accept k -> when (s.acceptedKey == k) $ Left "alreadyAccepted"
  unless (guardOk (applyMutation zero m s).roster) $ Left "lastAdmin"
  where
  member x = unless (Array.elem x (members s)) $ Left "targetNotMember"
  notAdmin x = when (Array.elem x (admins s)) $ Left "alreadyAdmin"

keeps :: State -> Proposal -> Boolean
keeps s p
  | isElect p.mutation =
      Array.elem p.proposer (members s) && Array.null (presentAdmins s)
  | otherwise = Array.elem p.proposer (admins s)

-- | Drop the proposals that lost their standing, and the approvals of
-- | whoever may no longer vote on them.
cleanup :: State -> State
cleanup s = s { proposals = map forget (Array.filter (keeps s) s.proposals) }
  where
  forget p = p { approvals = Array.filter (\x -> Array.elem x (voters p)) p.approvals }
  voters p
    | isElect p.mutation = members s
    | otherwise = admins s

-- | These go silent together, and their approvals are dropped.
hush :: Array Prefix -> State -> State
hush who s
  | Array.null who = s
  | otherwise = s
      { here = foldl (flip Set.delete) s.here who
      , proposals = map
          (\p -> p { approvals = Array.filter (\x -> not (Array.elem x who)) p.approvals })
          s.proposals
      }

seenAt :: State -> Prefix -> BigInt
seenAt s x = fromMaybe zero (Map.lookup x s.seen)

lapse :: BigInt -> State -> State
lapse t s =
  hush (Array.filter (\x -> seenAt s x + s.config.silence < t) (presentMembers s)) s

-- | Take the proposal off the open ones at `t`, apply its change if it is
-- | still valid, drop what lost its standing with it, and silence whoever
-- | new settings leave behind.
enact :: BigInt -> Proposal -> State -> State
enact t p s = case validAt s0 p.mutation of
  Left _ -> s0
  Right _ -> lapse t (cleanup (applyMutation t p.mutation s0))
  where
  s0 = s { proposals = Array.filter (\q -> q.id /= p.id) s.proposals }

-- | Enact, one at a time, what a majority of all admins approved.
enactFull :: BigInt -> State -> State
enactFull t s = case Array.find (passesFull s) s.proposals of
  Nothing -> s
  Just p -> enactFull t (enact t p s)

-- | The next thing to happen by itself.
data Tick
  = Silence (Array Prefix)
  | Deadline Proposal

-- | The next thing to happen up to `t`; at equal instants silence comes
-- | before a deadline, and an older proposal before a newer one.
nextTick :: BigInt -> BigInt -> State -> Maybe { at :: BigInt, tick :: Tick }
nextTick now t s = case quiet, deadline of
  Just q, Just d
    | d.at < q.at -> Just d
    | otherwise -> Just q
  Just q, Nothing -> Just q
  Nothing, d -> d
  where
  silences = Array.filter (\e -> e.at <= t)
    ( map (\x -> { x, at: max now (seenAt s x + s.config.silence + one) })
        (presentMembers s)
    )
  quiet = minimum (map _.at silences) <#> \i ->
    { at: i, tick: Silence (map _.x (Array.filter (\e -> e.at == i) silences)) }
  deadlines = Array.mapMaybe
    ( \p -> p.due >>= \d ->
        let
          i = max now d
        in
          if i <= t then Just { p, at: i } else Nothing
    )
    s.proposals
  deadline = minimum (map _.at deadlines) >>= \i ->
    Array.find (\e -> e.at == i) deadlines <#> \e ->
      { at: i, tick: Deadline e.p }

-- | Run the group forward to `t`.
advance :: BigInt -> State -> State
advance t s0 = go s0.lastTime s0
  where
  go now s = case nextTick now t s of
    Nothing -> s
    Just { at, tick: Silence who } -> go at (hush who s)
    Just { at, tick: Deadline p } -> go at (enactFull at (enact at p s))

direct :: Move -> State -> State
direct m s = case m.payload of
  Genesis c k -> s
    { roster = Roster { members: [ m.signer ], admins: [ m.signer ] }
    , config = c
    , acceptedKey = k
    }
  Add x ->
    let
      Roster r = s.roster
    in
      see x m.time s { roster = Roster r { members = Array.cons x r.members } }
  Leave -> s { roster = without m.signer s.roster }
  Propose mutation -> s
    { proposals = Array.snoc s.proposals
        { id: m.id, proposer: m.signer, mutation, approvals: [], due: Nothing }
    }
  Withdraw i -> s { proposals = Array.filter (\p -> p.id /= i) s.proposals }
  Approve i -> s
    { proposals = map
        ( \p ->
            if p.id == i then p { approvals = Array.snoc p.approvals m.signer }
            else p
        )
        s.proposals
    }
  Present -> s
  App _ -> s
  Come _ _ -> s
  Vouch _ _ -> s

mark :: BigInt -> BigInt -> State -> Proposal -> Proposal
mark skew t s p
  | passesPresent s p =
      p { due = Just (fromMaybe (t + skew + s.config.wait) p.due) }
  | otherwise = p { due = Nothing }

judge :: BigInt -> BigInt -> State -> State
judge skew t s =
  let
    s' = enactFull t (cleanup s)
  in
    s' { proposals = map (mark skew t s') s'.proposals }

-- | Lean `Group.step`: run forward to the action's time, mark the signer
-- | present, apply the action and judge the open proposals. It checks
-- | nothing; `admit` does.
step :: BigInt -> State -> Move -> State
step skew s m = case m.payload of
  Come a k -> arrive skew s m.signer m.time a k
  _ ->
    let
      -- any admin's signature cancels an election, whatever it goes on to do
      s1 = cleanup (see m.signer m.time (advance m.time s))
      s2 = direct m s1
    in
      (judge skew m.time s2) { lastTime = m.time, coming = [] }

-- | Lean `Group.step` of a coming. Until more than half of all the admins,
-- | silent or not, have said the same address and key, time does not run,
-- | nothing else happens and nobody is heard. Then the group is there: every
-- | member counts as heard, the open questions about where it is are gone, no
-- | wait has started, and the questions still open are judged.
arrive :: BigInt -> State -> Prefix -> BigInt -> Address -> ServerKey -> State
arrive skew s who t to k =
  if 2 * Array.length saying > Array.length (admins s) then
    (judge skew t landed) { lastTime = t, coming = [] }
  else s { coming = said, lastTime = t }
  where
  said = Array.snoc s.coming { comer: who, to, key: k }
  saying = Array.filter (\x -> Array.elem { comer: x, to, key: k } said) (admins s)
  landed = s
    { seen = foldl (\seen x -> Map.insert x t seen) s.seen (members s)
    , here = foldl (flip Set.insert) s.here (members s)
    , proposals = map (_ { due = Nothing })
        (Array.filter (not <<< ofPlace <<< _.mutation) s.proposals)
    , place = Just to
    , acceptedKey = k
    , coming = []
    }
  ofPlace = case _ of
    MoveTo _ _ -> true
    Accept _ -> true
    _ -> false

-- | Lean `membershipOk`, after the signer is known to be a member: the
-- | rules for a move against the group run forward to its time with the
-- | signer present. `ours` refuses an identity whose KEL is not among the
-- | validated ones or that was made for another group. A refusal is the
-- | server's class.
membershipOk
  :: BigInt
  -> (Prefix -> Either String Unit)
  -> State
  -> Move
  -> Either String Unit
membershipOk skew ours s m = case m.payload of
  Genesis c _ -> unless (configValid skew c) $ Left "invalidConfig"
  Add x -> do
    byAdmin
    ours x
    when (Array.elem x (members s)) $ Left "alreadyMember"
  Propose q -> do
    unless (isElect q) byAdmin
    case q of
      Configure c -> unless (configValid skew c) $ Left "invalidConfig"
      _ -> pure unit
    validAt s q
  -- open, and the signer's own: approvals already given do not matter
  Withdraw i -> case Array.find (\p -> p.id == i) s.proposals of
    Nothing -> Left "noSuchProposal"
    Just p -> unless (m.signer == p.proposer) $ Left "notProposer"
  Approve i -> do
    let found = Array.find (\p -> p.id == i) s.proposals
    when (isNothing found) $ Left "noSuchProposal"
    case found of
      Nothing -> pure unit
      Just p -> do
        when (Array.elem m.signer p.approvals) $ Left "alreadyApproved"
        let voters = if isElect p.mutation then presentMembers s else presentAdmins s
        if isElect p.mutation then
          unless (Array.null (presentAdmins s)) $ Left "adminPresent"
        else byAdmin
        when (m.signer == p.proposer && voters /= [ m.signer ]) $ Left "ownProposal"
  Leave -> unless (guardOk (direct m s).roster) $ Left "lastAdmin"
  Present -> pure unit
  App _ -> pure unit
  Vouch _ _ -> byAdmin
  Come to k -> do
    byAdmin
    when (Array.elem { comer: m.signer, to, key: k } s.coming) $ Left "alreadySaid"
    when (s.place == Just to && s.acceptedKey == k) $ Left "alreadyThere"
  where
  byAdmin = unless (Array.elem m.signer (admins s)) $ Left "notAnAdmin"

-- | Lean `groupOk` as a replay checks it, in the server's order: a
-- | genesis is signed by the founder whose identifier the group has; the
-- | signer is a member once what was due has happened (or the move is a
-- | genesis), the time does not go back, and `membershipOk` holds with the
-- | signer present. `home` is the group each identity was made for, none
-- | when its KEL is not among the validated ones. Gives the group after
-- | the step, or the server's refusal class.
admit
  :: BigInt
  -> (Prefix -> Maybe Prefix)
  -> Prefix
  -> State
  -> Move
  -> Either String State
admit skew home group s m = do
  when (genesis && home m.signer /= Just group) $ Left "notAFounder"
  -- a coming leaves time where it was
  let
    settled = case m.payload of
      Come _ _ -> s
      _ -> advance m.time s
  -- membership comes before the time: the first refusal is the server's
  unless (genesis || Array.elem m.signer (members settled)) $ Left "notAMember"
  unless (s.lastTime <= m.time) $ Left "timeBeforeLast"
  membershipOk skew ours (see m.signer m.time settled) m
  pure (step skew s m)
  where
  genesis = case m.payload of
    Genesis _ _ -> true
    _ -> false
  ours x = case home x of
    Nothing -> Left "memberNotHosted"
    Just g -> unless (g == group) $ Left "madeForAnotherGroup"
