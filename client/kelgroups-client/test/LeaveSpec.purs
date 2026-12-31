-- | A group that leaves a server: more than half of all the admins say
-- | where it comes, a server it does not come to yet says that it waits,
-- | and a copy started there is answered so.
module Test.LeaveSpec (checks) where

import Prelude

import Data.Argonaut.Core (Json, fromObject, fromString, stringify)
import Data.Argonaut.Core as J
import Data.Argonaut.Parser (jsonParser)
import Data.Either (Either(..), isLeft, isRight)
import Data.Foldable (all, foldl)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Foreign.Object as Object
import JS.BigInt as BigInt
import KelGroups.Client.Address (addressText)
import KelGroups.Client.Copy (startCopy)
import KelGroups.Client.Group (GroupView, decodeAction, replayGroup, viewRecord)
import KelGroups.Client.Kel (SyncRefusal(..), validateKel)
import KelGroups.Client.Reader (newReaderOver)
import KelGroups.Client.ServerKey (serverKeyText)
import KelGroups.Client.Sync (Transport, sync)
import Test.Check (check, effectful, property)
import Test.FakeServer (fakeTransport, newFake)
import Test.Fixtures (actionAnchor, comeP, interact, otherKey, presentP, proposeP, testKey, vouchP)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (Gen, randomSampleOne)
import Test.World (Intent(..), Team, World, act, genTeam, kels, sign, signerOf)

there :: String
there = "groups.example.org:8443"

elsewhere :: String
elsewhere = "other.example.org"

-- | The team with three admins: `a`, `b` and `c`.
three :: Team -> World
three t = act t.a (IGrant t.c) (act t.a (IAdd t.c) (act t.a (IGrant t.b) t.world))

-- | This admin's word that the group comes to an address with a key.
comes :: String -> String -> String -> World -> World
comes s to key w = sign w.head s (comeP to key) w

replayed :: World -> Either SyncRefusal GroupView
replayed w = do
  vs <- traverse (\(Tuple p es) -> Tuple p <$> validateKel es) (kels w)
  replayGroup w.group w.head (Map.fromFoldable vs)

placeOf :: World -> Either SyncRefusal (Maybe String)
placeOf w = replayed w <#> \v -> addressText <$> (viewRecord v).state.place

refusedFor :: String -> World -> Result
refusedFor why w = case replayed w of
  Left (RuleViolation r) | r.class == why -> Success
  Left r -> Failed ("refused for another reason: " <> show r)
  Right _ -> Failed ("not refused: " <> why)

both :: Array Result -> Result
both = foldl
  ( \acc r -> case acc of
      Success -> r
      f -> f
  )
  Success

-- | A server whose index says that it waits for the group there.
waiting :: String -> Transport -> Transport
waiting = saying "waits"

-- | A server whose index says this too.
saying :: String -> String -> Transport -> Transport
saying field a t = t
  { getIndex = \g -> do
      r <- t.getIndex g
      pure case jsonParser r.body of
        Right j -> r { body = stringify (J.caseJsonObject j (fromObject <<< Object.insert field (fromString a)) j) }
        Left _ -> r
  }

checks :: Array (Aff Boolean)
checks =
  [ check "leave/count" "the group is there once more than half of all the admins have said the same"
      [ property "of three" 10 do
          t <- genTeam
          let
            w = three t
            one = comes t.a there otherKey w
            two = comes t.b there otherKey one
          pure $ both
            [ placeOf one === Right Nothing
            , placeOf two === Right (Just there)
            , (replayed two <#> \v -> serverKeyText (viewRecord v).state.acceptedKey) === Right otherKey
            -- said again where it is: its server broke down and started over
            , placeOf (comes t.c there otherKey two) === Right (Just there)
            ]
      , property "another address or key does not count" 10 do
          t <- genTeam
          let one = comes t.a there otherKey (three t)
          pure $ both
            [ placeOf (comes t.b elsewhere otherKey one) === Right Nothing
            , placeOf (comes t.b there testKey one) === Right Nothing
            ]
      , property "anything else in between starts the count again" 10 do
          t <- genTeam
          let
            one = comes t.a there otherKey (three t)
            other = act t.b (IApp (fromString "ten")) one
          pure $ both
            [ placeOf (comes t.b there otherKey other) === Right Nothing
            , placeOf (comes t.c there otherKey (comes t.b there otherKey other)) === Right (Just there)
            ]
      , property "silent admins are counted" 10 do
          t <- genTeam
          let
            w = three t
            -- `a` alone signs after the others have gone silent
            later = w { time = w.time + BigInt.fromInt 2000000000 }
            alone = sign later.head t.a presentP later
          pure $ both
            [ (replayed alone <#> \v -> Set.toUnfoldable (viewRecord v).state.here) === Right [ t.a ]
            , placeOf (comes t.a there otherKey alone) === Right Nothing
            ]
      , property "refused" 10 do
          t <- genTeam
          let w = three t
          pure $ both
            [ refusedFor "alreadySaid" (comes t.a there otherKey (comes t.a there otherKey w))
            , refusedFor "notAnAdmin" (comes t.b there otherKey t.world)
            ]
      , property "carries nothing beside it" 10 do
          t <- genTeam
          let
            anchor = actionAnchor t.world.time t.world.group t.world.head (comeP there otherKey)
            read held = case Map.lookup t.a t.world.ids of
              Just id -> case interact [ held ] id of
                Tuple se _ -> isRight (decodeAction se)
              Nothing -> false
          pure $ both
            [ read anchor === true
            , read (locked anchor) === false
            ]
      ]
  , check "checkpoint/vouch" "an admin's word for a checkpoint is read, and changes nothing"
      [ property "by admins alone" 10 do
          t <- genTeam
          let
            w = three t
            vouches x at n = sign w.head x (vouchP at n) w
            digest = w.head
            groupOf v = let s = (viewRecord v).state in Tuple (Set.toUnfoldable s.here :: Array String) (map _.id s.proposals)
          pure $ both
            [ (groupOf <$> replayed (vouches t.a digest digest)) === (groupOf <$> replayed w)
            , refusedFor "notAnAdmin" (sign t.world.head t.b (vouchP digest digest) t.world)
            ]
      , property "names two digests" 10 do
          t <- genTeam
          let
            read at n = case Map.lookup t.a t.world.ids of
              Just id -> case interact [ actionAnchor t.world.time t.world.group t.world.head (vouchP at n) ] id of
                Tuple se _ -> isRight (decodeAction se)
              Nothing -> false
          pure $ both
            [ read t.world.head t.world.head === true
            , read "ten" t.world.head === false
            , read t.world.head "ten" === false
            ]
      ]
  , check "leave/arrival" "on arrival everyone is heard, and the open questions about where the group is are gone"
      [ property "open move" 10 do
          t <- genTeam
          let
            w = three t
            asked = sign w.head t.a (proposeP (moveTo elsewhere)) w
            later = asked { time = asked.time + BigInt.fromInt 2000000000 }
            arrived = comes t.b there otherKey (comes t.a there otherKey later)
          pure case replayed arrived of
            Right v ->
              let
                s = (viewRecord v).state
              in
                both
                  [ map _.id s.proposals === []
                  , if all (\m -> Set.member m s.here) [ t.a, t.b, t.c ] then Success
                    else Failed "a member is not heard"
                  , s.coming === []
                  ]
            Left r -> Failed (show r)
      ]
  , check "leave/waits" "a server that does not serve the group yet says so, and the reader is told"
      [ effectful "sync" do
          t <- liftEffect (randomSampleOne genTeam)
          let w = three t
          served <- fakeTransport <$> liftEffect (newFake w.group w.head (kels w))
          serving <- sync served w.group Nothing
          held <- sync (waiting there served) w.group Nothing
          odd <- sync (waiting "Example.org" served) w.group Nothing
          pure
            [ Tuple "served" (map waitsOf serving === Right Nothing)
            , Tuple "waits" (map waitsOf held === Right (Just there))
            , Tuple "not an address" (if isLeft odd then Success else Failed "read")
            ]
      , effectful "waits, and says where the group went" do
          t <- liftEffect (randomSampleOne genTeam)
          -- the group is there; the server it left waits for it again
          let w = comes t.b there otherKey (comes t.a there otherKey (three t))
          served <- fakeTransport <$> liftEffect (newFake w.group w.head (kels w))
          both <- sync (waiting elsewhere (saying "movedTo" there served)) w.group Nothing
          pure
            [ Tuple "waits" (map waitsOf both === Right (Just elsewhere))
            , Tuple "went" (map movedOf both === Right (Just there))
            ]
      , effectful "start" do
          t <- liftEffect (randomSampleOne genTeam)
          case signerOf t.a t.world of
            Nothing -> pure [ Tuple "signer" (Failed "none") ]
            Just s -> do
              let
                answering status body = liftEffect
                  (newReaderOver (\_ -> pure { status, body }) { base: "", host: "there" } s)
              taken <- answering 200 "{\"group\":\"g\"}" >>= \r -> startCopy r "{}"
              held <- answering 202 ("{\"group\":\"g\",\"waits\":\"" <> there <> "\"}") >>= \r -> startCopy r "{}"
              pure
                [ Tuple "served" (map startedOf taken === Right Nothing)
                , Tuple "waits" (map startedOf held === Right (Just there))
                ]
      ]
  ]
  where
  waitsOf v = addressText <$> (viewRecord v).waits
  movedOf v = addressText <$> (viewRecord v).movedTo
  startedOf s = addressText <$> s.waits

moveTo :: String -> Json
moveTo a = fromObject (Object.fromFoldable [ Tuple "key" (fromString otherKey), Tuple "t" (fromString "move"), Tuple "to" (fromString a) ])

-- | An anchor with something locked beside its payload.
locked :: Json -> Json
locked a = J.caseJsonObject a (fromObject <<< Object.insert "locked" (fromString "AAAA")) a
