-- | The rules of a group that never stalls: the scenarios of
-- | `lean/KelGroups/Sovereign/Example.lean`, case by case, against the
-- | client's rules, with the model's clock skew of one second. The same
-- | cases run against the server in `test/NeverStallsSpec.hs`.
module Test.RulesSpec (checks) where

import Prelude hiding (add)

import Data.Argonaut.Core (fromString)
import Data.Either (Either(..))
import Data.Foldable (foldM)
import Data.Maybe (Maybe(..))
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import KelGroups.Client.Rules
  ( Config
  , Move
  , Mutation(..)
  , Payload(..)
  , Roster(..)
  , State
  , ThresholdRule(..)
  , admit
  , emptyState
  , presentAdmins
  )
import Test.Check (check, examples)
import Test.QuickCheck ((===))

cfg :: Number -> Number -> Config
cfg silence wait = { silence, wait, threshold: MoreThan 1.0 2.0 }

-- | Silence 30, wait 7.
month :: Config
month = cfg 30.0 7.0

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

move :: Number -> String -> Payload -> Move
move time signer payload = { id: "", signer, time, payload }

create :: Number -> String -> Config -> Move
create t s c = move t s (Genesis c)

add :: Number -> String -> String -> Move
add t s x = move t s (Add x)

propose :: Number -> String -> String -> Mutation -> Move
propose t s id m = { id, signer: s, time: t, payload: Propose m }

approve :: Number -> String -> String -> Move
approve t s i = move t s (Approve i)

sign :: Number -> String -> Move
sign t s = move t s Present

offer :: State -> Move -> Either String State
offer = admit 1.0 (const true)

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

dues :: Either String State -> Either String (Array (Maybe Number))
dues = map (map _.due <<< _.proposals)

approvalsOf :: Either String State -> Either String (Array (Array String))
approvalsOf = map (map _.approvals <<< _.proposals)

configOf :: Either String State -> Either String { silence :: Number, wait :: Number }
configOf = map \s -> { silence: s.config.silence, wait: s.config.wait }

two :: Config -> Array Move
two c =
  [ create 0.0 alice c
  , add 0.0 alice bob
  , propose 0.0 alice "1" (Grant bob)
  , approve 0.0 alice "1"
  ]

three :: Config -> Array Move
three c = two c <>
  [ add 0.0 alice carol
  , propose 0.0 alice "2" (Grant carol)
  , approve 0.0 bob "2"
  ]

four :: Config -> Array Move
four c = three c <>
  [ add 0.0 alice dave
  , propose 0.0 alice "3" (Grant dave)
  , approve 0.0 bob "3"
  , approve 0.0 carol "3"
  ]

five :: Config -> Array Move
five c = four c <>
  [ add 0.0 alice erin
  , propose 0.0 alice "4" (Grant erin)
  , approve 0.0 bob "4"
  , approve 0.0 carol "4"
  ]

-- | One admin and two members.
lone :: Either String State
lone = founded [ create 0.0 alice month, add 0.0 alice bob, add 0.0 alice carol ]

due :: Number -> Either String (Array (Maybe Number))
due t = Right [ Just t ]

who :: Array String -> Either String (Array String)
who = Right

checks :: Array (Aff Boolean)
checks =
  [ check "never-stalls/presence"
      "a silent admin is not counted and an election waits, cancelled by any admin's signature"
      [ examples
          let
            away = run lone
              [ propose 95.0 bob "5" (Elect bob), approve 95.0 bob "5" ]
            home = run away [ sign 100.0 alice ]
          in
            [ Tuple "nobody is elected while an admin is present"
                (refusal lone (propose 30.0 bob "5" (Elect bob)) === Just "adminPresent")
            , Tuple "an election waits while she is away" (dues away === due 103.0)
            , Tuple "her signature cancels it" (dues home === Right [])
            , Tuple "she stays the only admin" (adminsOf home === who [ alice ])
            , Tuple "too late, the decision stays"
                (adminsOf (run away [ sign 104.0 alice ]) === who [ bob, alice ])
            ]
      , examples
          let
            vacant = run lone
              [ propose 31.0 bob "5" (Elect bob), approve 32.0 carol "5" ]
            elected = run vacant [ sign 40.0 bob ]
            buried = run elected
              [ propose 40.0 bob "6" (Remove alice), approve 40.0 bob "6", sign 48.0 bob ]
          in
            [ Tuple "members elect one of them after the wait" (dues vacant === due 40.0)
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
              [ propose 31.0 alice "5" (Remove bob), approve 31.0 alice "5" ]
          in
            [ Tuple "the proposer may not approve while the other is present"
                (refusal (run pair [ propose 20.0 alice "5" (Remove bob) ]) (approve 20.0 alice "5") === Just "ownProposal")
            , Tuple "but may once the other is silent" (dues removing === due 39.0)
            , Tuple "not removed before the deadline"
                (membersOf (run removing [ sign 38.0 alice ]) === who [ bob, alice ])
            , Tuple "removed at the deadline"
                (membersOf (run removing [ sign 39.0 alice ]) === who [ alice ])
            ]
      , examples
          let
            contested = run (founded (two month))
              [ propose 40.0 alice "5" (Remove bob), approve 40.0 alice "5" ]
          in
            [ Tuple "waiting" (dues contested === due 48.0)
            , Tuple "cancelled by the target" (dues (run contested [ sign 43.0 bob ]) === Right [ Nothing ])
            , Tuple "and it stays cancelled"
                (membersOf (run contested [ sign 43.0 bob, sign 60.0 alice ]) === who [ bob, alice ])
            , Tuple "the target is no member after the deadline"
                (refusal contested (sign 48.0 bob) === Just "notAMember")
            ]
      , examples
          let
            g = run (founded (three month))
              [ propose 31.0 alice "5" (Remove carol), approve 32.0 bob "5" ]
            full = run (founded (four month))
              [ sign 31.0 carol, propose 31.0 alice "5" (Remove dave), approve 31.0 bob "5" ]
          in
            [ Tuple "two of three: waits" (dues g === due 40.0)
            , Tuple "not yet" (adminsOf (run g [ sign 39.0 alice ]) === who [ carol, bob, alice ])
            , Tuple "then" (adminsOf (run g [ sign 40.0 alice ]) === who [ bob, alice ])
            , Tuple "two of four: waits for nothing yet" (dues full === Right [ Nothing ])
            , Tuple "three of four takes effect at once"
                (adminsOf (run full [ approve 32.0 carol "5" ]) === who [ carol, bob, alice ])
            ]
      ]
  , check "never-stalls/approvals"
      "an approval is dropped when its signer goes silent, leaves or loses the admin role"
      [ examples
          let
            back = run (founded (five month))
              [ propose 1.0 alice "9" (Remove erin)
              , approve 1.0 bob "9"
              , approve 1.0 carol "9"
              , sign 25.0 alice
              , sign 25.0 carol
              , sign 25.0 dave
              , sign 32.0 alice
              ]
            demoted = run (founded (five month))
              [ propose 1.0 alice "9" (Remove erin)
              , approve 1.0 bob "9"
              , propose 1.0 alice "8" (Revoke bob)
              , approve 1.0 carol "8"
              , approve 1.0 dave "8"
              , approve 1.0 erin "8"
              ]
            left = run (founded (five month))
              [ propose 1.0 alice "9" (Remove erin)
              , approve 1.0 bob "9"
              , move 2.0 bob Leave
              ]
          in
            [ Tuple "silent: dropped" (approvalsOf back === Right [ [ carol ] ])
            , Tuple "demoted: dropped" (approvalsOf demoted === Right [ [] ])
            , Tuple "left: dropped" (approvalsOf left === Right [ [] ])
            ]
      ]
  , check "never-stalls/settings"
      "settings change by vote, under the old wait, and invalid ones are refused"
      [ examples
          let
            trio = founded (three month)
            shorter = run trio
              [ propose 1.0 alice "5" (Configure (cfg 10.0 3.0)), approve 1.0 bob "5" ]
            silently = run trio
              [ propose 31.0 alice "5" (Configure (cfg 30.0 2.0)), approve 31.0 bob "5" ]
            old = Right { silence: 30.0, wait: 7.0 }
            refusedSettings c = refusal (Right emptyState) (create 0.0 alice c) === Just "invalidConfig"
          in
            [ Tuple "not before a majority of all" (configOf shorter === old)
            , Tuple "with it, at once"
                (configOf (run shorter [ approve 1.0 carol "5" ]) === Right { silence: 10.0, wait: 3.0 })
            , Tuple "through silence, it waits under the old wait" (dues silently === due 39.0)
            , Tuple "not before" (configOf (run silently [ sign 38.0 alice ]) === old)
            , Tuple "then"
                (configOf (run silently [ sign 39.0 alice ]) === Right { silence: 30.0, wait: 2.0 })
            , Tuple "wait not above the skew" (refusedSettings (cfg 30.0 1.0))
            , Tuple "silence not above the skew" (refusedSettings (cfg 1.0 7.0))
            , Tuple "a threshold nobody is needed for"
                (refusedSettings (cfg 30.0 7.0) { threshold = AtLeast 0.0 1.0 })
            , Tuple "the last admin cannot leave members behind"
                (refusal lone (move 1.0 alice Leave) === Just "lastAdmin")
            , Tuple "time does not go back"
                (refusal (run lone [ sign 5.0 bob ]) (move 4.0 bob (App (fromString "x"))) === Just "timeBeforeLast")
            ]
      ]
  ]
