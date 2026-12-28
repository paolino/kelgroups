-- | The rules of a group that never stalls: the scenarios of
-- | `lean/KelGroups/Sovereign/Example.lean`, case by case, against the
-- | client's rules, with the model's clock skew of one second. The same
-- | cases run against the server in `test/NeverStallsSpec.hs`.
module Test.RulesSpec (checks) where

import Prelude hiding (add)

import Data.Argonaut.Core (fromString)
import Data.Array as Array
import Data.Either (Either(..), fromRight)
import Data.Foldable (foldM)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import JS.BigInt (BigInt)
import JS.BigInt as BigInt
import KelGroups.Client.Address (address)
import KelGroups.Client.Rules
  ( Config
  , Move
  , Mutation(..)
  , Payload(..)
  , Roster(..)
  , State
  , ThresholdRule(..)
  , admit
  , advance
  , emptyState
  , presentAdmins
  )
import KelGroups.Client.ServerKey (ServerKey, noServerKey, serverKey)
import Test.Check (check, examples)
import Test.Fixtures (otherKey, testKey)
import Test.QuickCheck ((===))

big :: Int -> BigInt
big = BigInt.fromInt

cfg :: Int -> Int -> Config
cfg silence wait =
  { silence: big silence, wait: big wait, threshold: MoreThan (big 1) (big 2), rulesVersion: one }

-- | Silence 30, wait 7.
month :: Config
month = cfg 30 7

alice :: String
alice = "alice"

bob :: String
bob = "bob"

carol :: String
carol = "carol"

dave :: String
dave = "dave"

erin :: String
erin = "erin"

move :: Int -> String -> Payload -> Move
move time signer payload = { id: "", signer, time: big time, payload }

create :: Int -> String -> Config -> Move
create t s c = move t s (Genesis c (keyed testKey))

-- | The key with this text.
keyed :: String -> ServerKey
keyed = fromRight noServerKey <<< serverKey

add :: Int -> String -> String -> Move
add t s x = move t s (Add x)

propose :: Int -> String -> String -> Mutation -> Move
propose t s id m = { id, signer: s, time: big t, payload: Propose m }

approve :: Int -> String -> String -> Move
approve t s i = move t s (Approve i)

sign :: Int -> String -> Move
sign t s = move t s Present

withdraw :: Int -> String -> String -> Move
withdraw t s i = move t s (Withdraw i)

offer :: State -> Move -> Either String State
offer = admit (big 1) (const (Just "g")) "g"

-- | Run moves that must all be admitted.
run :: Either String State -> Array Move -> Either String State
run s ms = s >>= \s0 -> foldM offer s0 ms

founded :: Array Move -> Either String State
founded = run (Right emptyState)

refusal :: Either String State -> Move -> Maybe String
refusal s m = case s of
  Left r -> Just ("the group was not built: " <> r)
  Right g -> case offer g m of
    Left r -> Just r
    Right _ -> Nothing

membersOf :: Either String State -> Either String (Array String)
membersOf = map \{ roster: Roster r } -> r.members

adminsOf :: Either String State -> Either String (Array String)
adminsOf = map \{ roster: Roster r } -> r.admins

presentOf :: Either String State -> Either String (Array String)
presentOf = map presentAdmins

dues :: Either String State -> Either String (Array (Maybe BigInt))
dues = map (map _.due <<< _.proposals)

approvalsOf :: Either String State -> Either String (Array (Array String))
approvalsOf = map (map _.approvals <<< _.proposals)

configOf :: Either String State -> Either String { silence :: BigInt, wait :: BigInt }
configOf = map \s -> { silence: s.config.silence, wait: s.config.wait }

settings :: Int -> Int -> Either String { silence :: BigInt, wait :: BigInt }
settings silence wait = Right { silence: big silence, wait: big wait }

two :: Config -> Array Move
two c =
  [ create 0 alice c
  , add 0 alice bob
  , propose 0 alice "1" (Grant bob)
  , approve 0 alice "1"
  ]

three :: Config -> Array Move
three c = two c <>
  [ add 0 alice carol
  , propose 0 alice "2" (Grant carol)
  , approve 0 bob "2"
  ]

four :: Config -> Array Move
four c = three c <>
  [ add 0 alice dave
  , propose 0 alice "3" (Grant dave)
  , approve 0 bob "3"
  , approve 0 carol "3"
  ]

five :: Config -> Array Move
five c = four c <>
  [ add 0 alice erin
  , propose 0 alice "4" (Grant erin)
  , approve 0 bob "4"
  , approve 0 carol "4"
  ]

-- | One admin and two members.
lone :: Either String State
lone = founded [ create 0 alice month, add 0 alice bob, add 0 alice carol ]

due :: Int -> Either String (Array (Maybe BigInt))
due t = Right [ Just (big t) ]

who :: Array String -> Either String (Array String)
who = Right

checks :: Array (Aff Boolean)
checks =
  [ check "never-stalls/presence"
      "a silent admin is not counted and an election waits, cancelled by any admin's signature"
      [ examples
          let
            away = run lone
              [ propose 95 bob "5" (Elect bob), approve 95 bob "5" ]
            home = run away [ sign 100 alice ]
          in
            [ Tuple "nobody is elected while an admin is present"
                (refusal lone (propose 30 bob "5" (Elect bob)) === Just "adminPresent")
            , Tuple "an election waits while she is away" (dues away === due 103)
            , Tuple "her signature cancels it" (dues home === Right [])
            , Tuple "she stays the only admin" (adminsOf home === who [ alice ])
            , Tuple "too late, the decision stays"
                (adminsOf (run away [ sign 104 alice ]) === who [ bob, alice ])
            ]
      , examples
          let
            vacant = run lone
              [ propose 31 bob "5" (Elect bob), approve 32 carol "5" ]
            elected = run vacant [ sign 40 bob ]
            buried = run elected
              [ propose 40 bob "6" (Remove alice), approve 40 bob "6", sign 48 bob ]
          in
            [ Tuple "members elect one of them after the wait" (dues vacant === due 40)
            , Tuple "no admin is present" (presentOf vacant === who [])
            , Tuple "the elected member is an admin" (adminsOf elected === who [ bob, alice ])
            , Tuple "and present" (presentOf elected === who [ bob ])
            , Tuple "who removes the silent one" (membersOf buried === who [ carol, bob ])
            ]
      ]
  , check "never-stalls/waits"
      "without a majority of all a change waits, and the target's signature cancels it"
      [ examples
          let
            pair = founded (two month)
            removing = run pair
              [ propose 31 alice "5" (Remove bob), approve 31 alice "5" ]
          in
            [ Tuple "the proposer may not approve while the other is present"
                (refusal (run pair [ propose 20 alice "5" (Remove bob) ]) (approve 20 alice "5") === Just "ownProposal")
            , Tuple "but may once the other is silent" (dues removing === due 39)
            , Tuple "not removed before the deadline"
                (membersOf (run removing [ sign 38 alice ]) === who [ bob, alice ])
            , Tuple "removed at the deadline"
                (membersOf (run removing [ sign 39 alice ]) === who [ alice ])
            ]
      , examples
          let
            contested = run (founded (two month))
              [ propose 40 alice "5" (Remove bob), approve 40 alice "5" ]
          in
            [ Tuple "waiting" (dues contested === due 48)
            , Tuple "cancelled by the target" (dues (run contested [ sign 43 bob ]) === Right [ Nothing ])
            , Tuple "and it stays cancelled"
                (membersOf (run contested [ sign 43 bob, sign 60 alice ]) === who [ bob, alice ])
            , Tuple "the target is no member after the deadline"
                (refusal contested (sign 48 bob) === Just "notAMember")
            ]
      , examples
          let
            g = run (founded (three month))
              [ propose 31 alice "5" (Remove carol), approve 32 bob "5" ]
            full = run (founded (four month))
              [ sign 31 carol, propose 31 alice "5" (Remove dave), approve 31 bob "5" ]
          in
            [ Tuple "one of three is removed on the other's approval" (dues g === Right [])
            , Tuple "at once" (adminsOf g === who [ bob, alice ])
            , Tuple "two of four: waits for nothing yet" (dues full === Right [ Nothing ])
            , Tuple "three of four takes effect at once"
                (adminsOf (run full [ approve 32 carol "5" ]) === who [ carol, bob, alice ])
            ]
      ]
  , check "never-stalls/approvals"
      "an approval is dropped when its signer goes silent, leaves or loses the admin role"
      [ examples
          let
            back = run (founded (five month <> [ add 0 alice "frank" ]))
              [ propose 1 alice "9" (Remove "frank")
              , approve 1 bob "9"
              , approve 1 carol "9"
              , sign 25 alice
              , sign 25 carol
              , sign 25 dave
              , sign 32 alice
              ]
            demoted = run (founded (five month))
              [ propose 1 alice "9" (Remove erin)
              , approve 1 bob "9"
              , propose 1 alice "8" (Revoke bob)
              , approve 1 carol "8"
              , approve 1 dave "8"
              ]
            left = run (founded (five month))
              [ propose 1 alice "9" (Remove erin)
              , approve 1 bob "9"
              , move 2 bob Leave
              ]
          in
            [ Tuple "silent: dropped" (approvalsOf back === Right [ [ carol ] ])
            , Tuple "demoted: dropped" (approvalsOf demoted === Right [ [] ])
            , Tuple "left: dropped" (approvalsOf left === Right [ [] ])
            ]
      ]
  , check "never-stalls/signed"
      "a wait needs somebody who signs"
      [ examples
          let
            lastSigner = run (founded (five (cfg 14 3)))
              [ propose 1 alice "5" (Remove erin)
              , sign 2 carol
              , sign 2 dave
              , sign 2 erin
              , approve 3 bob "5"
              ]
            readAt t = map (advance (big t))
          in
            [ Tuple "no deadline with the last signature" (dues lastSigner === Right [ Nothing ])
            , Tuple "one admin is still counted" (presentOf (readAt 17 lastSigner) === who [ bob ])
            , Tuple "and nothing waits" (dues (readAt 17 lastSigner) === Right [ Nothing ])
            , Tuple "nothing happens" (membersOf (readAt 100 lastSigner) === membersOf lastSigner)
            , Tuple "none from a later signature that counts another"
                (dues (run lastSigner [ sign 20 carol ]) === Right [ Nothing ])
            ]
      ]
  , check "never-stalls/concerned"
      "with three or more admins, the admin concerned has no say on their own removal"
      [ examples
          let
            trio = founded (three month)
            withDave = founded (three month <> [ add 0 alice dave ])
            against = run withDave [ propose 1 alice "5" (Remove carol) ]
            bobs = run against [ approve 1 bob "5" ]
            hers = run against [ approve 1 carol "5" ]
            revoked = run trio [ propose 1 alice "5" (Revoke carol), approve 1 bob "5" ]
            plain = run withDave [ propose 1 alice "5" (Remove dave), approve 1 bob "5" ]
          in
            [ Tuple "removed on the other admin's approval" (adminsOf bobs === who [ bob, alice ])
            , Tuple "and no longer a member" (membersOf bobs === who [ dave, bob, alice ])
            , Tuple "may approve" (approvalsOf hers === Right [ [ carol ] ])
            , Tuple "without being counted" (adminsOf hers === who [ carol, bob, alice ])
            , Tuple "the proposer alone is not enough"
                (refusal against (approve 1 alice "5") === Just "ownProposal")
            , Tuple "the end of an admin role too" (adminsOf revoked === who [ bob, alice ])
            , Tuple "a plain member still takes two of three"
                (membersOf plain === who [ dave, carol, bob, alice ])
            ]
      , examples
          let
            four4 = run (founded (four month))
              [ propose 1 alice "5" (Remove dave), approve 1 bob "5" ]
            five5 = run (founded (five month))
              [ propose 1 alice "5" (Remove erin), approve 1 bob "5" ]
          in
            [ Tuple "four: one of the three others is not enough"
                (adminsOf four4 === who [ dave, carol, bob, alice ])
            , Tuple "four: the concerned one adds nothing"
                (adminsOf (run four4 [ approve 1 dave "5" ]) === who [ dave, carol, bob, alice ])
            , Tuple "four: two are"
                (adminsOf (run four4 [ approve 1 carol "5" ]) === who [ carol, bob, alice ])
            , Tuple "five: one is not enough"
                (adminsOf five5 === who [ erin, dave, carol, bob, alice ])
            , Tuple "five: two of the four others are"
                (adminsOf (run five5 [ approve 1 carol "5" ]) === who [ dave, carol, bob, alice ])
            ]
      , examples
          let
            trio = founded (three month)
            consented = run trio [ propose 1 alice "5" (Remove carol), approve 1 carol "5" ]
            unanswered = run trio [ propose 1 alice "5" (Remove carol), move 2 bob Leave ]
            silentBob = run trio
              [ sign 25 alice, sign 25 carol, propose 31 alice "5" (Remove carol) ]
            alone = run trio [ propose 31 alice "5" (Remove carol), approve 31 alice "5" ]
            stepping = run trio [ propose 31 alice "5" (Revoke alice), approve 31 alice "5" ]
          in
            [ Tuple "two admins left: the approval given now counts"
                (membersOf (run consented [ move 2 bob Leave ]) === who [ alice ])
            , Tuple "two admins left: an unanswered removal stays open" (dues unanswered === Right [ Nothing ])
            , Tuple "and is theirs to accept"
                (membersOf (run unanswered [ approve 3 carol "5" ]) === who [ alice ])
            , Tuple "with one admin silent, the concerned one still counts as present"
                (refusal silentBob (approve 31 alice "5") === Just "ownProposal")
            , Tuple "until the silent one returns"
                (adminsOf (run silentBob [ approve 40 bob "5" ]) === who [ bob, alice ])
            , Tuple "with both silent, it waits" (dues alone === due 39)
            , Tuple "and then removes" (adminsOf (run alone [ sign 39 alice ]) === who [ bob, alice ])
            , Tuple "alone, one cannot end their own role" (dues stepping === Right [ Nothing ])
            , Tuple "but can leave"
                (adminsOf (run stepping [ move 32 alice Leave ]) === who [ carol, bob ])
            ]
      , examples
          ( [ Remove carol, Revoke carol ] >>= \mu ->
              let
                trio = founded (three month)
                daveSilent approval = run (founded (four month))
                  [ sign 25 bob, sign 25 carol, propose 31 alice "5" mu, approval ]
                waiting = daveSilent (approve 31 bob "5")
                alone = run trio [ propose 31 alice "5" mu, approve 31 alice "5" ]
                present = run trio
                  [ sign 25 carol, propose 31 alice "5" mu, approve 31 carol "5" ]
              in
                [ Tuple "left out of the majority of those present" (dues waiting === due 39)
                , Tuple "and then decided"
                    (adminsOf (run waiting [ sign 39 alice ]) === who [ dave, bob, alice ])
                , Tuple "their approval adds nothing among those present"
                    (dues (daveSilent (approve 31 carol "5")) === Right [ Nothing ])
                , Tuple "alone, the wait starts" (dues alone === due 39)
                , Tuple "their coming back cancels it"
                    (dues (run alone [ sign 32 carol ]) === Right [ Nothing ])
                , Tuple "their presence is no approval" (dues present === Right [ Nothing ])
                ]
          )
      ]
  , check "take-back/proposer"
      "the proposer alone takes an open proposal back, and only that goes"
      [ examples
          let
            team = founded (five month)
            asked = run team [ propose 1 alice "9" (Remove erin), approve 1 bob "9" ]
            back = run asked [ withdraw 2 alice "9" ]
            pendingRemoval = run (founded (two month))
              [ propose 40 alice "5" (Remove bob), approve 40 alice "5" ]
            away = run lone [ propose 95 bob "5" (Elect bob) ]
            -- two questions by different proposers: another admin's, asked
            -- before they fell silent, approved and waiting; then her own
            both = run (founded (three month))
              [ add 0 alice dave
              , propose 0 bob "8" (Remove dave)
              , approve 40 alice "8"
              , propose 40 alice "9" (Grant dave)
              ]
            waiting =
              { id: "8"
              , proposer: bob
              , mutation: Remove dave
              , approvals: [ alice ]
              , due: Just (big 48)
              }
          in
            [ Tuple "open with an approval" (approvalsOf asked === Right [ [ bob ] ])
            , Tuple "ended, though approved" (approvalsOf back === Right [])
            , Tuple "members unchanged" (membersOf back === membersOf asked)
            , Tuple "admins unchanged" (adminsOf back === adminsOf asked)
            , Tuple "settings unchanged" (configOf back === configOf asked)
            , Tuple "not by another admin" (refusal asked (withdraw 2 bob "9") === Just "notProposer")
            , Tuple "not one that is not open" (refusal asked (withdraw 2 alice "8") === Just "noSuchProposal")
            , Tuple "nothing left to approve" (refusal back (approve 3 carol "9") === Just "noSuchProposal")
            , Tuple "proposed again, with no approvals"
                (approvalsOf (run back [ propose 3 alice "10" (Remove erin) ]) === Right [ [] ])
            , Tuple "a waiting decision, before its wait is over"
                ( membersOf (run pendingRemoval [ withdraw 47 alice "5", sign 60 alice ])
                    === who [ bob, alice ]
                )
            , Tuple "not once its wait is over"
                (refusal pendingRemoval (withdraw 48 alice "5") === Just "noSuchProposal")
            , Tuple "an election, not by another member"
                (refusal away (withdraw 96 carol "5") === Just "notProposer")
            , Tuple "an election, by the member who made it"
                (dues (run away [ withdraw 96 bob "5" ]) === Right [])
            , Tuple "two questions are open"
                (map (map _.id <<< _.proposals) both === Right [ "8", "9" ])
            , Tuple "one of them approved and waiting"
                (map (Array.take 1 <<< _.proposals) both === Right [ waiting ])
            , Tuple "taking the other back leaves it as it was"
                (map _.proposals (run both [ withdraw 41 alice "9" ]) === Right [ waiting ])
            ]
      ]
  , check "said/key"
      "the group accepts the key of its first action, then the one it votes, or the one it moves to"
      [ examples
          let
            trio = founded (three month)
            voted m = run trio [ propose 1 alice "5" m, approve 1 bob "5", approve 1 carol "5" ]
            keyOf = map _.acceptedKey
            there = address "groups.example.org"
          in
            [ Tuple "at the start" (keyOf trio === Right (keyed testKey))
            , Tuple "not by one admin alone"
                (keyOf (run trio [ propose 1 alice "5" (Accept (keyed otherKey)) ]) === Right (keyed testKey))
            , Tuple "by a vote" (keyOf (voted (Accept (keyed otherKey))) === Right (keyed otherKey))
            , Tuple "with a move"
                (map (\a -> keyOf (voted (MoveTo a (keyed otherKey)))) there === Right (Right (keyed otherKey)))
            , Tuple "not the one accepted already"
                (refusal trio (propose 1 alice "5" (Accept (keyed testKey))) === Just "alreadyAccepted")
            ]
      ]
  , check "never-stalls/settings"
      "settings change by vote, under the old wait, and invalid ones are refused"
      [ examples
          let
            trio = founded (three month)
            shorter = run trio
              [ propose 1 alice "5" (Configure (cfg 10 3)), approve 1 bob "5" ]
            silently = run trio
              [ propose 31 alice "5" (Configure (cfg 30 2)), approve 31 bob "5" ]
            old = settings 30 7
            refusedSettings c = refusal (Right emptyState) (create 0 alice c) === Just "invalidConfig"
          in
            [ Tuple "not before a majority of all" (configOf shorter === old)
            , Tuple "with it, at once"
                (configOf (run shorter [ approve 1 carol "5" ]) === settings 10 3)
            , Tuple "through silence, it waits under the old wait" (dues silently === due 39)
            , Tuple "not before" (configOf (run silently [ sign 38 alice ]) === old)
            , Tuple "then"
                (configOf (run silently [ sign 39 alice ]) === settings 30 2)
            , Tuple "wait not above the skew" (refusedSettings (cfg 30 1))
            , Tuple "silence not above the skew" (refusedSettings (cfg 1 7))
            , Tuple "a threshold nobody is needed for"
                (refusedSettings (cfg 30 7) { threshold = AtLeast (big 0) (big 1) })
            , Tuple "the last admin cannot leave members behind"
                (refusal lone (move 1 alice Leave) === Just "lastAdmin")
            , Tuple "time does not go back"
                (refusal (run lone [ sign 5 bob ]) (move 4 bob (App (fromString "x"))) === Just "timeBeforeLast")
            ]
      ]
  ]
