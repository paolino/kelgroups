-- | A group that moves to another server, and the copy that starts it
-- | there: the address, the vote, what a view says of a server that the
-- | group has left, and the reading of a file.
module Test.MoveSpec (checks, copyOf, movedBy) where

import Prelude

import Data.Argonaut.Core (Json, fromObject, fromString, stringify)
import Data.Argonaut.Core as J
import Data.Argonaut.Parser (jsonParser)
import Data.Either (Either(..), isLeft)
import Data.Map as Map
import Data.Maybe (Maybe(..), maybe)
import Data.String (Pattern(..), Replacement(..), joinWith, replace)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Foreign.Object as Object
import KelGroups.Client.Address (address, addressText)
import KelGroups.Client.Copy (readCopy)
import KelGroups.Client.Group (GroupView, closedFor, replayGroup, viewRecord)
import KelGroups.Client.Kel (SyncRefusal(..), encodeSignedEvent, validateKel)
import KelGroups.Client.Sync (Transport, sync)
import Test.Check (check, effectful, examples, property)
import Test.FakeServer (fakeTransport, newFake)
import Test.Fixtures (approveP, otherKey, proposeP, testKey)
import Test.GroupSpec (matches)
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (Gen, chooseInt, randomSampleOne)
import Test.World (Intent(..), Team, World, act, genRun, genTeam, kels, sign)

moveTo :: String -> String -> Json
moveTo k a = proposeP (fromObject (Object.fromFoldable [ Tuple "key" (fromString k), Tuple "t" (fromString "move"), Tuple "to" (fromString a) ]))

-- | The team after its only admin moved it to this address.
movedBy :: String -> String -> Team -> World
movedBy k a t = sign w.head t.a (approveP w.head) w
  where
  w = sign t.world.head t.a (moveTo k a) t.world

replayed :: World -> Either SyncRefusal GroupView
replayed w = do
  vs <- traverse (\(Tuple p es) -> Tuple p <$> validateKel es) (kels w)
  replayGroup w.group w.head (Map.fromFoldable vs)

placeOf :: Either SyncRefusal GroupView -> Either SyncRefusal (Maybe String)
placeOf = map \v -> addressText <$> (viewRecord v).state.place

movedToOf :: GroupView -> Maybe String
movedToOf v = addressText <$> (viewRecord v).movedTo

copyOf :: World -> String
copyOf w = "{\"copy\":\"kelgroups 1\",\"group\":" <> stringify (fromString w.group)
  <> ",\"kels\":["
  <> joinWith "," (map (\(Tuple _ es) -> "[" <> joinWith "," (map encodeSignedEvent es) <> "]") (kels w))
  <> "]}"

-- | A server whose index says that the group moved there.
saying :: String -> Transport -> Transport
saying a t = t
  { getIndex = \g -> do
      r <- t.getIndex g
      pure case jsonParser r.body of
        Right j -> r { body = stringify (J.caseJsonObject j (fromObject <<< Object.insert "movedTo" (fromString a)) j) }
        Left _ -> r
  }

there :: String
there = "groups.example.org:8443"

checks :: Array (Aff Boolean)
checks =
  [ check "move/address" "one spelling for one server, and nothing but a server"
      [ examples (map right goods <> map wrong bads) ]
  , check "move/vote" "the group is where the admins moved it, and only once decided"
      [ property "moved" 10 do
          t <- genTeam
          let proposed = sign t.world.head t.a (moveTo otherKey there) t.world
          pure $ all
            [ placeOf (replayed proposed) === Right Nothing
            , placeOf (replayed (movedBy otherKey there t)) === Right (Just there)
            ]
      , property "refused" 10 do
          t <- genTeam
          let
            moved = movedBy otherKey there t
            again = sign moved.head t.a (moveTo otherKey there) moved
            spelled = sign t.world.head t.a (moveTo otherKey "Example.org") t.world
          pure $ all
            [ refusedFor "alreadyThere" (replayed again)
            , if isLeft (replayed spelled) then Success else Failed "an address of another spelling was read"
            ]
      ]
  , check "move/closed" "a server that says the group has left is believed only when the history says it"
      [ property "view" 10 do
          t <- genTeam
          pure case replayed (movedBy otherKey there t), replayed t.world of
            Right moved, Right still -> all
              [ (closedFor there moved >>= movedToOf) === Just there
              , (closedFor "other.example.org" moved >>= movedToOf) === Nothing
              , (closedFor there still >>= movedToOf) === Nothing
              , movedToOf moved === Nothing
              ]
            _, _ -> Failed "not replayed"
      , effectful "sync" do
          t <- liftEffect (randomSampleOne genTeam)
          let w = movedBy otherKey there t
          served <- fakeTransport <$> liftEffect (newFake w.group w.head (kels w))
          before <- fakeTransport <$> liftEffect (newFake t.world.group t.world.head (kels t.world))
          silent <- sync served w.group Nothing
          closed <- sync (saying there served) w.group Nothing
          lied <- sync (saying there before) t.world.group Nothing
          pure
            [ Tuple "nothing said" (map movedToOf silent === Right Nothing)
            , Tuple "said, and so" (map movedToOf closed === Right (Just there))
            , Tuple "said, and not so" (if isLeft lied then Success else Failed "believed")
            ]
      ]
  , check "move/copy" "a file gives the group of its histories, or says what is wrong"
      [ property "read" 15 do
          t <- genTeam
          n <- chooseInt 0 8
          w <- genRun n t.world
          pure (matches w (readCopy (copyOf w)))
      , property "altered" 10 altered
      , examples
          [ Tuple "not a copy" (notRead "hello")
          , Tuple "another kind" (notRead "{\"copy\":\"kelgroups 2\",\"group\":\"\",\"kels\":[]}")
          , Tuple "without the group" (notRead "{\"copy\":\"kelgroups 1\",\"group\":\"\",\"kels\":[]}")
          ]
      ]
  ]
  where
  right a = Tuple a (map addressText (address a) === Right a)
  wrong a = Tuple a (if isLeft (address a) then Success else Failed "read")
  goods = [ "example.org", "groups.example.org:8443", "localhost:8080", "192.168.1.4", "a-b.example" ]
  bads =
    [ ""
    , "https://example.org"
    , "example.org/"
    , "example.org:443"
    , "example.org:80"
    , "example.org:"
    , "example.org:0"
    , "example.org:08"
    , "example.org:65536"
    , "example.org:1:2"
    , "Example.org"
    , "example.org."
    , ".example.org"
    , "-a.org"
    , "a-.org"
    , "a b.org"
    , "me@example.org"
    , "è.org"
    ]

refusedFor :: String -> Either SyncRefusal GroupView -> Result
refusedFor why = case _ of
  Left (RuleViolation r) | r.class == why -> Success
  Left r -> Failed ("refused for another reason: " <> show r)
  Right _ -> Failed ("not refused: " <> why)

notRead :: String -> Result
notRead t = case readCopy t of
  Left (Transport { detail }) | detail /= "" -> Success
  Left r -> Failed (show r)
  Right _ -> Failed "read"

-- | What a member wrote, changed in the file.
altered :: Gen Result
altered = do
  t <- genTeam
  let
    w = act t.b (IApp (fromString "ten")) t.world
    file = copyOf w
    changed = replace (Pattern "\"ten\"") (Replacement "\"two\"") file
  pure
    if changed == file then Failed "nothing to change"
    else maybe Success (const (Failed "read")) (either' (readCopy changed))
  where
  either' = case _ of
    Right v -> Just v
    Left _ -> Nothing

all :: Array Result -> Result
all rs = case traverse one rs of
  Left why -> Failed why
  Right _ -> Success
  where
  one = case _ of
    Success -> Right unit
    Failed why -> Left why
