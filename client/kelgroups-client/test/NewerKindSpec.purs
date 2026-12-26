-- | A history with a kind of key this program does not know.
-- |
-- | A key, a promised key or a signature that is written as CESR writes
-- | one, with a code this program does not know, was made by a newer
-- | program. The history that holds it is refused for that and for nothing
-- | else: it is not said to be altered, and it is not read as something
-- | else.
module Test.NewerKindSpec (checks) where

import Prelude

import Data.Argonaut.Core (Json, fromObject, fromString, stringify)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.String (joinWith)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import Foreign.Object as Object
import KelGroups.Client.Copy (readCopy)
import KelGroups.Client.Kel
  ( SyncRefusal(..)
  , encodeSignedEvent
  , extendKel
  , validateKel
  )
import KelGroups.Client.Sync (sync)
import Keri.Event (Event(..), eventPrefix)
import Keri.Kel (SignedEvent)
import Test.Check (Part, check, effectful, property)
import Test.FakeServer (fakeTransport, newFake, setState)
import Test.Fixtures
  ( Ident
  , Keys
  , genKeysN
  , incept
  , inceptN
  , interact
  , lastEvent
  , resaid
  , rotate
  , signWith
  , snOf
  )
import Test.QuickCheck (Result(..), (===))
import Test.QuickCheck.Gen (Gen, randomSampleOne)
import Test.World as W

obj :: Array (Tuple String Json) -> Json
obj = fromObject <<< Object.fromFoldable

repeated :: Int -> String -> String
repeated n c = joinWith "" (Array.replicate n c)

-- | As CESR writes a secp256k1 public key, which this program does not know.
newerKey :: String
newerKey = "1AAB" <> repeated 44 "A"

-- | As CESR writes a secp256k1 signature.
newerSignature :: String
newerSignature = "0C" <> repeated 86 "A"

-- | As CESR writes a BLAKE3 digest: the promise of a key in another way.
newerDigest :: String
newerDigest = "E" <> repeated 43 "A"

-- | An honest founder, and the keys of their next rotation.
type World =
  { current :: Keys
  , next :: Keys
  , later :: Keys
  }

genWorld :: Gen World
genWorld = do
  current <- genKeysN 1 1
  next <- genKeysN 1 1
  later <- genKeysN 1 1
  pure { current, next, later }

founded :: World -> Ident
founded w = incept w.current w.next

-- | One signature more, made in a newer way.
alsoSigned :: String -> SignedEvent -> SignedEvent
alsoSigned s se =
  se { signatures = Array.snoc se.signatures { index: 1, signature: s } }

inceptionWith :: (Event -> Event) -> World -> SignedEvent
inceptionWith f w = lastEvent (inceptN f w.current w.next)

-- | The honest rotation with one change, signed by the revealed key.
rotationWith :: (Event -> Event) -> World -> SignedEvent
rotationWith f w =
  let
    id = founded w
    Tuple good _ = rotate w.later id
  in
    signWith id.next.pairs (resaid (f good.event))

saying :: Array Json -> World -> SignedEvent
saying anchors w = lastEvent (after (interact anchors (founded w)))
  where
  after (Tuple _ id) = id

-- | The three places a group's history names the key of a server.
namingServer :: String -> Array (Tuple String Json)
namingServer k =
  [ Tuple "a founding" (payload [ s "t" "genesis", s "server" k ])
  , Tuple "a move" (mutation [ s "t" "move", s "to" "new.example", s "key" k ])
  , Tuple "a new key of the server" (mutation [ s "t" "accept", s "key" k ])
  ]
  where
  s name value = Tuple name (fromString value)
  payload fields = obj [ Tuple "payload" (obj fields) ]
  mutation fields = payload [ s "t" "propose", Tuple "mutation" (obj fields) ]

-- | Every history of one identity that holds something of a newer kind.
histories :: World -> Array (Tuple String (Array SignedEvent))
histories w =
  [ Tuple "a key at the start"
      [ inceptionWith
          case _ of
            Inception d -> Inception d { keys = Array.snoc d.keys newerKey }
            other -> other
          w
      ]
  , Tuple "a promised key at the start"
      [ inceptionWith
          case _ of
            Inception d -> Inception d { nextKeys = Array.snoc d.nextKeys newerDigest }
            other -> other
          w
      ]
  , Tuple "a signature at the start" [ alsoSigned newerSignature honest ]
  , Tuple "a revealed key"
      [ honest
      , rotationWith
          case _ of
            Rotation d -> Rotation d { keys = Array.snoc d.keys newerKey }
            other -> other
          w
      ]
  , Tuple "a promised key at a change of key"
      [ honest
      , rotationWith
          case _ of
            Rotation d -> Rotation d { nextKeys = Array.snoc d.nextKeys newerDigest }
            other -> other
          w
      ]
  , Tuple "a signature of a change of key"
      [ honest, alsoSigned newerSignature (rotationWith identity w) ]
  , Tuple "a signature of an action"
      [ honest, alsoSigned newerSignature (saying [] w) ]
  ]
    <> map (\(Tuple what a) -> Tuple ("the server's key in " <> what) [ honest, saying [ a ] w ])
      (namingServer newerKey)
  where
  honest = lastEvent (founded w)

-- | Which refusal a history gets, its events dropped.
judged :: Array SignedEvent -> Either SyncRefusal Unit
judged = map (const unit) <<< validateKel

-- | The refusal of a history of a newer kind, at its last event.
newer :: Array SignedEvent -> Either SyncRefusal Unit
newer ses = case Array.head ses, Array.last ses of
  Just first, Just last ->
    Left (NewerKind { prefix: eventPrefix first.event, s: snOf last })
  _, _ -> Right unit

copyOf :: String -> Array SignedEvent -> String
copyOf group ses =
  "{\"copy\":\"kelgroups 1\",\"group\":" <> stringify (fromString group)
    <> ",\"kels\":[["
    <> joinWith "," (map encodeSignedEvent ses)
    <> "]]}"

-- | Every history of one world, judged and named.
each
  :: forall a
   . Eq a
  => Show a
  => World
  -> (Array SignedEvent -> a)
  -> (Array SignedEvent -> a)
  -> Result
each w got expected =
  map (\(Tuple what ses) -> Tuple what (got ses)) (histories w)
    === map (\(Tuple what ses) -> Tuple what (expected ses)) (histories w)

kelParts :: Array Part
kelParts =
  [ property "wherever it stands in a history" 1 do
      w <- genWorld
      pure (each w judged newer)
  , property "not what a wrong signature of a known kind is" 1 do
      w <- genWorld
      let
        honest = lastEvent (founded w)
        refused s = judged [ alsoSigned s honest ]
        wrong = Left
          (KelInvalid { prefix: eventPrefix honest.event, s: 0, reason: "invalidSignatures" })
      pure ([ refused ("0B" <> repeated 86 "A"), refused "0CAAA" ] === [ wrong, wrong ])
  , property "not said of a history that was altered" 1 do
      w <- genWorld
      let
        se = inceptionWith
          case _ of
            Inception d -> Inception d { keys = Array.snoc d.keys newerKey }
            other -> other
          w
        altered = se
          { event = case se.event of
              Inception d -> Inception d { signingThreshold = 2 }
              other -> other
          }
      pure $ judged [ altered ]
        === Left
          (KelInvalid { prefix: eventPrefix se.event, s: 0, reason: "saidMismatch" })
  , property "nor of one that rewrites what was read" 1 do
      w <- genWorld
      let
        honest = lastEvent (founded w)
        next = alsoSigned newerSignature (saying [] w)
      pure $ map (const unit) (validateKel [ honest ] >>= \k -> extendKel k [ next ])
        === newer [ honest, next ]
  ]

copyParts :: Array Part
copyParts =
  [ property "a file holding it" 1 do
      w <- genWorld
      let
        group = eventPrefix (lastEvent (founded w)).event
        read ses = map (const unit) (readCopy (copyOf group ses))
      pure (each w read newer)
  ]

syncParts :: Array Part
syncParts =
  [ effectful "a server answering with it" do
      t <- liftEffect (randomSampleOne W.genTeam)
      let w = t.world
      f <- liftEffect (newFake w.group w.head (W.kels w))
      let tr = fakeTransport f
      before <- sync tr w.group Nothing
      case before, W.ident t.a w of
        Right view, Just idA -> do
          let
            Tuple good _ = interact [] idA
            next = alsoSigned newerSignature good
            served = map
              (\(Tuple p es) -> Tuple p (if p == t.a then Array.snoc es next else es))
              (W.kels w)
            refusal = Left (NewerKind { prefix: t.a, s: snOf next })
          liftEffect (setState f w.head served)
          fresh <- sync tr w.group Nothing
          again <- sync tr w.group (Just view)
          pure
            [ Tuple "read for the first time" (map (const unit) fresh === refusal)
            , Tuple "after what was read before" (map (const unit) again === refusal)
            ]
        _, _ -> pure [ Tuple "setup" (Failed "no view") ]
  ]

checks :: Array (Aff Boolean)
checks =
  [ check "kinds/kel" "a history of a newer kind of key is refused as that" kelParts
  , check "kinds/copy" "a file holding it is refused as that" copyParts
  , check "kinds/sync" "a server answering with it is refused as that" syncParts
  ]
