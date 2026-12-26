-- | A history with a kind of key this program does not know.
-- |
-- | A key, a promised key or a server's key that is written as CESR writes
-- | one, with a code this program does not know, was made by a newer
-- | program. What this program can check of the history that holds it is
-- | checked first; only when all of that holds is it refused as newer.
module Test.NewerKindSpec (checks) where

import Prelude

import Data.Argonaut.Core
  ( Json
  , caseJsonObject
  , fromBoolean
  , fromNumber
  , fromObject
  , fromString
  , stringify
  )
import Data.Argonaut.Parser (jsonParser)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Maybe (Maybe(..))
import Data.String (joinWith)
import Data.String as String
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff)
import Effect.Class (liftEffect)
import FFI.Blake3 as Blake3
import FFI.TextEncoder as TE
import Foreign.Object as Object
import KelGroups.Client.Copy (readCopy)
import KelGroups.Client.Kel
  ( SyncRefusal(..)
  , anchor
  , anchorText
  , encodeSignedEvent
  , extendKel
  , newerKindReason
  , validateKel
  )
import KelGroups.Client.Sync (sync)
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as CesrEncode
import Keri.Event (Event(..), eventDigest, eventPrefix)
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
  -- | Keys that nobody promised
  , stranger :: Keys
  }

genWorld :: Gen World
genWorld = do
  current <- genKeysN 1 1
  next <- genKeysN 1 1
  later <- genKeysN 1 1
  stranger <- genKeysN 1 1
  pure { current, next, later, stranger }

founded :: World -> Ident
founded w = incept w.current w.next

-- | One signature more, at a place of its own, written in a newer way.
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

-- | The promise of a key: the digest of its text, whatever its kind.
promiseOf :: String -> String
promiseOf k =
  CesrEncode.encode
    { code: Blake2bDigest, raw: Blake3.hash (TE.encodeUtf8 k) }

-- | A founder who promised a key of a newer kind, and the change of key
-- | that reveals this one, signed where that key stands.
revealing :: String -> World -> Array SignedEvent
revealing k w =
  [ first, { event: change, signatures: [ { index: 0, signature: newerSignature } ] } ]
  where
  first = inceptionWith
    case _ of
      Inception d -> Inception d { nextKeys = [ promiseOf newerKey ] }
      other -> other
    w
  id = (founded w) { tip = eventDigest first.event, prefix = eventPrefix first.event }
  Tuple good _ = rotate w.later id
  change = resaid case good.event of
    Rotation d -> Rotation d { keys = [ k ] }
    other -> other

withNewerKey :: World -> SignedEvent
withNewerKey = inceptionWith
  case _ of
    Inception d -> Inception d { keys = Array.snoc d.keys newerKey }
    other -> other

-- | Every history of one identity that holds something of a newer kind and
-- | nothing wrong that this program could see.
histories :: World -> Array (Tuple String (Array SignedEvent))
histories w =
  [ Tuple "a key at the start" [ withNewerKey w ]
  , Tuple "a promised key at the start"
      [ inceptionWith
          case _ of
            Inception d -> Inception d { nextKeys = Array.snoc d.nextKeys newerDigest }
            other -> other
          w
      ]
  , Tuple "a promised key, revealed" (revealing newerKey w)
  , Tuple "a promised key at a change of key"
      [ honest
      , rotationWith
          case _ of
            Rotation d -> Rotation d { nextKeys = Array.snoc d.nextKeys newerDigest }
            other -> other
          w
      ]
  ]
    <> map (\(Tuple what a) -> Tuple ("the server's key in " <> what) [ honest, saying [ a ] w ])
      (namingServer newerKey)
  where
  honest = lastEvent (founded w)

-- | Histories with something wrong that this program can see, though they
-- | hold something of a newer kind too, or look as if they did.
wrongs :: World -> Array { what :: String, ses :: Array SignedEvent, why :: String }
wrongs w =
  [ { what: "an amount altered, signed with a known code"
    , ses: [ honest, altered knownSignature ]
    , why: "invalidSignatures"
    }
  , { what: "an amount altered, signed with an unknown code"
    , ses: [ honest, altered newerSignature ]
    , why: "invalidSignatures"
    }
  , { what: "a change of key to a stranger's key"
    , ses: [ honest, toStranger ]
    , why: "commitmentNotRevealed"
    }
  , { what: "the same, with one more signature of an unknown code"
    , ses: [ honest, alsoSigned newerSignature toStranger ]
    , why: "commitmentNotRevealed"
    }
  , { what: "one letter of the last signature changed"
    , ses: [ honest, spoiled (paid 10.0) ]
    , why: "invalidSignatures"
    }
  , { what: "a stranger's key of a newer kind, never promised"
    , ses: revealing ("1AAB" <> repeated 44 "B") w
    , why: "commitmentNotRevealed"
    }
  , { what: "one signature more at the start"
    , ses: [ alsoSigned newerSignature honest ]
    , why: "invalidSignatures"
    }
  , { what: "one signature more on a change of key"
    , ses: [ honest, alsoSigned newerSignature (rotationWith identity w) ]
    , why: "invalidSignatures"
    }
  , { what: "one signature more on an action"
    , ses: [ honest, alsoSigned newerSignature (paid 10.0) ]
    , why: "invalidSignatures"
    }
  , { what: "a wrong signature beside a key of a newer kind"
    , ses: [ (withNewerKey w) { signatures = [ { index: 0, signature: knownSignature } ] } ]
    , why: "invalidSignatures"
    }
  , { what: "no signature beside a key of a newer kind"
    , ses: [ (withNewerKey w) { signatures = [] } ]
    , why: "invalidSignatures"
    }
  , { what: "a wrong signature of an action naming a newer server's key"
    , ses:
        [ honest
        , (saying (Array.take 1 (map (\(Tuple _ a) -> a) (namingServer newerKey))) w)
            { signatures = [ { index: 0, signature: knownSignature } ] }
        ]
    , why: "invalidSignatures"
    }
  ]
  where
  honest = lastEvent (founded w)
  knownSignature = "0B" <> repeated 86 "A"
  paid n = saying [ obj [ Tuple "paid" (fromNumber n) ] ] w
  altered signature =
    { event: (paid 1000.0).event, signatures: [ { index: 0, signature } ] }
  toStranger =
    let
      id = founded w
      Tuple good _ = rotate w.later (id { next = w.stranger })
    in
      good
  spoiled se = se
    { signatures = map
        (\x -> x { signature = "1" <> String.drop 1 x.signature })
        se.signatures
    }

-- | A newer program that brings a new kind of key may write what stands
-- | beside it in another way too.
besides :: World -> Array (Tuple String (Array SignedEvent))
besides w =
  [ Tuple "no ML-KEM key at the start" [ newerWith (Object.delete "quantum") w ]
  , Tuple "something more at the start"
      [ newerWith (Object.insert "more" (fromBoolean true)) w ]
  , Tuple "something more beside a new promise"
      [ lastEvent (founded w)
      , rotationWith
          case _ of
            Rotation d -> Rotation d
              { nextKeys = Array.snoc d.nextKeys newerDigest
              , anchors = Array.snoc d.anchors (anchor (obj [ Tuple "more" (fromBoolean true) ]))
              }
            other -> other
          w
      ]
  , Tuple "an action naming a newer server's key, written in a newer way"
      [ lastEvent (founded w)
      , saying (Array.take 1 (map (\(Tuple _ a) -> a) (namingServer newerKey)) <> [ fromNumber 1.5 ]) w
      ]
  ]

-- | A newer key at the start, and the anchors beside it changed.
newerWith :: (Object.Object Json -> Object.Object Json) -> World -> SignedEvent
newerWith f = inceptionWith
  case _ of
    Inception d -> Inception d
      { keys = Array.snoc d.keys newerKey, anchors = map beside d.anchors }
    other -> other
  where
  beside held = case jsonParser (anchorText held) of
    Right j -> anchor (caseJsonObject j (fromObject <<< f) j)
    Left _ -> held

wronglySigned :: World -> SignedEvent
wronglySigned w = (lastEvent (founded w))
  { signatures = [ { index: 0, signature: "0B" <> repeated 86 "A" } ] }

-- | Which refusal a history gets, its events dropped.
judged :: Array SignedEvent -> Either SyncRefusal Unit
judged = map (const unit) <<< validateKel

-- | The refusal of a history that breaks the rule at its last event.
wrong :: String -> Array SignedEvent -> Either SyncRefusal Unit
wrong reason ses = case Array.head ses, Array.last ses of
  Just first, Just last ->
    Left (KelInvalid { prefix: eventPrefix first.event, s: snOf last, reason })
  _, _ -> Right unit

-- | The refusal of a history of a newer kind, at its last event.
newer :: Array SignedEvent -> Either SyncRefusal Unit
newer ses = case Array.head ses, Array.last ses of
  Just first, Just last ->
    Left (NewerKind { prefix: eventPrefix first.event, s: snOf last })
  _, _ -> Right unit

copyOf :: String -> Array (Array SignedEvent) -> String
copyOf group histories' =
  "{\"copy\":\"kelgroups 1\",\"group\":" <> stringify (fromString group)
    <> ",\"kels\":["
    <> joinWith "," (map (\ses -> "[" <> joinWith "," (map encodeSignedEvent ses) <> "]") histories')
    <> "]}"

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
  , property "not said where something can be seen to be wrong" 1 do
      w <- genWorld
      let
        got = map (\x -> Tuple x.what (judged x.ses)) (wrongs w)
        expected = map (\x -> Tuple x.what (wrong x.why x.ses)) (wrongs w)
      pure (got === expected)
  , property "said too when what stands beside the key is new" 1 do
      w <- genWorld
      let
        got = map (\(Tuple what ses) -> Tuple what (judged ses)) (besides w)
        expected = map (\(Tuple what ses) -> Tuple what (newer ses)) (besides w)
        unsigned = (newerWith (Object.delete "quantum") w)
          { signatures = [ { index: 0, signature: "0B" <> repeated 86 "A" } ] }
      pure
        if got /= expected then got === expected
        else judged [ unsigned ] === wrong "invalidSignatures" [ unsigned ]
  , property "said in words that vouch for nothing" 1 do
      pure $ newerKindReason ===
        "holds a kind of key this program does not know, so it cannot say whether it is right; a newer version may"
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
  , property "said after what was read, when the rest holds" 1 do
      w <- genWorld
      let
        honest = lastEvent (founded w)
        named = saying (Array.take 1 (map (\(Tuple _ a) -> a) (namingServer newerKey))) w
      pure $ refreshed honest named === newer [ honest, named ]
  , property "not said after what was read, when something is wrong" 1 do
      w <- genWorld
      let
        honest = lastEvent (founded w)
        next = alsoSigned newerSignature (saying [] w)
      pure $ refreshed honest next === Left
        (HistoryRewritten { prefix: eventPrefix honest.event, s: 1 })
  ]
  where
  refreshed honest next =
    map (const unit) (validateKel [ honest ] >>= \k -> extendKel k [ next ])

copyParts :: Array Part
copyParts =
  [ property "a file holding it" 1 do
      w <- genWorld
      let
        group = eventPrefix (lastEvent (founded w)).event
        read ses = map (const unit) (readCopy (copyOf group [ ses ]))
      pure (each w read newer)
  , property "not said of a file that holds a fault in another history" 1 do
      w <- genWorld
      other <- genWorld
      let
        group = eventPrefix (lastEvent (founded w)).event
        read histories' = map (const unit) (readCopy (copyOf group histories'))
        unreadable = [ withNewerKey w ]
        faulty = [ wronglySigned other ]
        refusal = wrong "invalidSignatures" faulty
      pure $ [ read [ unreadable, faulty ], read [ faulty, unreadable ] ] === [ refusal, refusal ]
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
            Tuple next _ = interact
              (Array.take 1 (map (\(Tuple _ a) -> a) (namingServer newerKey)))
              idA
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
  , effectful "another history with a fault" do
      t <- liftEffect (randomSampleOne W.genTeam)
      let w = t.world
      f <- liftEffect (newFake w.group w.head (W.kels w))
      let tr = fakeTransport f
      before <- sync tr w.group Nothing
      case before, W.ident t.a w, W.ident t.b w of
        Right view, Just idA, Just idB -> do
          -- newer in one history and altered in the other, both ways round,
          -- so that the newer one is read first in one of them
          let
            newerIn id = case interact
              (Array.take 1 (map (\(Tuple _ a) -> a) (namingServer newerKey)))
              id of
              Tuple next _ -> next
            alteredIn id = case interact [] id of
              Tuple next _ -> next
                { signatures = [ { index: 0, signature: "0B" <> repeated 86 "A" } ] }
            served news bad = map
              ( \(Tuple p es) -> Tuple p
                  if p == news.prefix then Array.snoc es (newerIn news)
                  else if p == bad.prefix then Array.snoc es (alteredIn bad)
                  else es
              )
              (W.kels w)
            tried news bad = do
              liftEffect (setState f w.head (served news bad))
              fresh <- sync tr w.group Nothing
              again <- sync tr w.group (Just view)
              let s = snOf (alteredIn bad)
              pure
                [ Tuple "for the first time" (map (const unit) fresh === Left (KelInvalid { prefix: bad.prefix, s, reason: "invalidSignatures" }))
                , Tuple "after what was read before" (map (const unit) again === Left (HistoryRewritten { prefix: bad.prefix, s }))
                ]
          one <- tried idA idB
          two <- tried idB idA
          pure (one <> two)
        _, _, _ -> pure [ Tuple "setup" (Failed "no view") ]
  ]

checks :: Array (Aff Boolean)
checks =
  [ check "kinds/kel" "a history of a newer kind of key is refused as that" kelParts
  , check "kinds/copy" "a file holding it is refused as that" copyParts
  , check "kinds/sync" "a server answering with it is refused as that" syncParts
  ]
