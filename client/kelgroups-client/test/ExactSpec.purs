-- | A group's times are whole numbers of any size and its events are
-- | signed bytes: the client computes and writes them as the server does.
module Test.ExactSpec
  ( checks
  , genesisText
  , beyond
  , appData
  , serverOrder
  ) where

import Prelude

import Data.Argonaut.Core (Json, fromBoolean, fromObject)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (fold)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (Pattern(..), contains)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff, throwError)
import Effect.Class (liftEffect)
import Effect.Exception (error)
import Foreign.Object as Object
import JS.BigInt (BigInt)
import JS.BigInt as BigInt
import KelGroups.Client.Exact as Exact
import KelGroups.Client.Group (GroupView, Mutation(..), Payload(..), Roster(..), Signer, viewRecord)
import KelGroups.Client.Sync (Submission(..), Transport, act, sync)
import Test.Check (check, effectful)
import Test.FakeServer (fakeCalls, fakeTransport, newFake)
import Test.Fixtures (digestOf, genKeys, incept, interactText, joining, testKey)
import Test.QuickCheck ((===))
import Test.QuickCheck.Gen (randomSampleOne)

-- | Settings no JavaScript number holds: a silence of ten minutes, a wait
-- | and a threshold past 2^53.
type Settings = { wait :: String, num :: String, den :: String }

beyond :: Settings
beyond =
  { wait: "9007199254740993"
  , num: "9007199254740992"
  , den: "9007199254740993"
  }

-- | The anchor of a genesis signed at `time`, as text.
genesisText :: String -> BigInt -> Settings -> String
genesisText key time s =
  "{\"payload\":{\"config\":{\"silence\":600,\"threshold\":{\"den\":" <> s.den
    <> ",\"num\":"
    <> s.num
    <> ",\"t\":\"moreThan\"},\"wait\":"
    <> s.wait
    <> "},\"server\":\"" <> key <> "\",\"t\":\"genesis\"},\"time\":"
    <> BigInt.toString time
    <> "}"

-- | Application data whose keys JavaScript would list the other way round.
appData :: Json
appData = fromObject $ Object.fromFoldable
  [ Tuple "2" (fromBoolean false), Tuple "10" (fromBoolean true) ]

serverOrder :: String
serverOrder = "\"data\":{\"10\":true,\"2\":false}"

int :: String -> BigInt
int s = fromMaybe zero (BigInt.fromString s)

fail :: forall a. String -> Aff a
fail = throwError <<< error

type Founded =
  { transport :: Transport
  , view :: GroupView
  , signer :: Signer
  , other :: String
  , posted :: Aff (Array String)
  }

-- | A group founded on the stand-in server, with a second identity hosted
-- | outside it.
founded :: BigInt -> Settings -> Aff Founded
founded time settings = do
  a <- liftEffect (randomSampleOne (incept <$> genKeys <*> genKeys))
  b <- liftEffect (randomSampleOne (joining a.prefix <$> genKeys <*> genKeys))
  signer <- case Array.head a.current.pairs of
    Just kp -> pure { prefix: a.prefix, secretKey: kp.secretKey }
    Nothing -> fail "no key"
  let
    Tuple genesis a' = interactText [ genesisText testKey time settings ] a
    g = a.prefix
  f <- liftEffect
    (newFake g (digestOf genesis) [ Tuple a.prefix a'.events, Tuple b.prefix b.events ])
  let transport = fakeTransport f
  view <- resync transport g Nothing
  pure
    { transport
    , view
    , signer
    , other: b.prefix
    , posted: liftEffect (_.posts <$> fakeCalls f)
    }

resync :: Transport -> String -> Maybe GroupView -> Aff GroupView
resync t g previous = sync t g previous >>= case _ of
  Right v -> pure v
  Left r -> fail ("sync refused: " <> show r)

-- | Sign `p` at `time`, have it admitted, and sync.
at :: Founded -> BigInt -> GroupView -> Payload -> Aff (Tuple String GroupView)
at g time view p = act (pure time) g.transport g.signer view p >>= case _ of
  Right (Admitted a) ->
    Tuple a.head <$> resync g.transport (viewRecord view).group (Just view)
  r -> fail ("not admitted: " <> show r)

-- | The proposal of a removal that waits 9007199254740990 seconds: the
-- | deadline, and the members after the admin signs again at `later`.
removal
  :: String
  -> Aff { due :: Array (Maybe BigInt), members :: Int }
removal later = do
  let
    t0 = int "1798094097"
    t1 = int "1798094699"
  g <- founded t0 { wait: "9007199254740990", num: "1", den: "2" }
  Tuple _ v1 <- at g t0 g.view (Add g.other)
  Tuple grant v2 <- at g t0 v1 (Propose (Grant g.other))
  Tuple _ v3 <- at g t0 v2 (Approve grant)
  Tuple remove v4 <- at g t1 v3 (Propose (Remove g.other))
  Tuple _ v5 <- at g t1 v4 (Approve remove)
  Tuple _ v6 <- at g (int later) v5 Present
  let Roster r = (viewRecord v6).roster
  pure
    { due: map _.due (viewRecord v5).state.proposals
    , members: Array.length r.members
    }

checks :: Array (Aff Boolean)
checks =
  [ check "keri-numbers/unit" "a whole number is as long as KERI programs read it"
      [ effectful "a number of 4300 digits and one more" $ pure
          [ Tuple "only the shorter one is taken"
              ( map (\n -> Exact.plain ("{\"n\":-" <> fold (Array.replicate n "9") <> "}")) [ 4300, 4301 ]
                  === [ true, false ]
              )
          ]
      ]
  , check "exact-bytes/unit"
      "integers past 2^53 and application keys like numbers are read, computed and signed as the server does"
      [ effectful "a deadline past 2^53" do
          before <- removal "9007201052835988"
          on <- removal "9007201052835989"
          pure
            [ Tuple "the deadline is exact"
                (before.due === [ Just (int "9007201052835989") ])
            , Tuple "one second before it, both are members" (before.members === 2)
            , Tuple "on it, the removal has happened" (on.members === 1)
            ]
      , effectful "settings past 2^53" do
          g <- founded (int "1000") beyond
          let config = (viewRecord g.view).state.config
          pure
            [ Tuple "read exactly"
                (Tuple config.wait (show config.threshold) === Tuple (int beyond.wait) ("MoreThan " <> show (int beyond.num) <> "/" <> show (int beyond.den)))
            ]
      , effectful "application data with keys like numbers" do
          g <- founded (int "1000") beyond
          Tuple _ v1 <- at g (int "1000") g.view (App appData)
          sent <- g.posted
          pure
            [ Tuple "signed in the server's key order"
                (map (contains (Pattern serverOrder)) sent === [ true ])
            , Tuple "and replayed" (Array.length (viewRecord v1).chain === 2)
            ]
      ]
  ]
