-- | Legitimately signed member KELs and group actions for the client
-- | checks: real Ed25519 keys (tweetnacl, from generated seeds), real
-- | next-key commitments, events built with the keri-purs constructors
-- | and signed over their canonical serialization. Variants that break
-- | one rule change one field, recompute the SAID and sign again, so
-- | every other rule still holds.
-- |
-- | Anchors are written here from the wire form of the server module
-- | header (`KelGroups.Group`), independently of the client's encoder.
module Test.Fixtures
  ( Keys
  , Ident
  , genPair
  , genKeys
  , genKeysN
  , pubKey
  , commit
  , signWith
  , signIdx
  , incept
  , inceptAs
  , joining
  , foundPurpose
  , joinPurpose
  , inceptN
  , inceptWith
  , quantumText
  , rotate
  , rotateAs
  , interact
  , interactText
  , resaid
  , sizedAs
  , withEvent
  , lastEvent
  , testTime
  , testKey
  , otherKey
  , genesisAnchor
  , genesisAnchorAt
  , genesisWith
  , actionAnchor
  , addP
  , proposeP
  , comeP
  , vouchP
  , approveP
  , removeM
  , grantM
  , revokeM
  , electM
  , configureM
  , configJ
  , leaveP
  , presentP
  , appP
  , digestOf
  , snOf
  , signer
  ) where

import Prelude

import Data.Argonaut.Core (Json, fromNumber, fromObject, fromString, toObject)
import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Either (fromRight)
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Tuple (Tuple(..))
import FFI.KeyBytes (fromArray, fromSeed, toArray)
import FFI.TextEncoder (byteLength, encodeUtf8)
import FFI.TweetNaCl (KeyPair)
import FFI.TweetNaCl as NaCl
import Foreign.Object as Object
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as Cesr
import Keri.Crypto.Digest (computeSaid, saidPlaceholder)
import Keri.Event (Event(..), eventDigest, eventSequenceNumber)
import Keri.Event.Inception (mkInception)
import Keri.Event.Rotation (mkRotation)
import Keri.Event.Version (mkVersion, versionPlaceholder)
import JS.BigInt (BigInt)
import JS.BigInt as BigInt
import KelGroups.Client.Exact (canonical)
import KelGroups.Client.Kel (anchor, eventText, interaction)
import KelGroups.Client.Locked (quantumOf)
import Keri.Kel (SignedEvent)
import Keri.KeyState.PreRotation (commitKey)
import Test.QuickCheck.Gen (Gen, chooseInt, vectorOf)
import Test.Vectors (base64Url)

-- | Key pairs and their signing threshold.
type Keys = { pairs :: Array KeyPair, threshold :: Int }

-- | An identity: its KEL so far and the keys that control it.
type Ident =
  { prefix :: String
  , events :: Array SignedEvent
  , sn :: Int
  , tip :: String
  , current :: Keys
  , next :: Keys
  -- | The group its inception says it is for; a founder's is its own
  , home :: String
  }

genPair :: Gen KeyPair
genPair = fromSeed <<< fromArray <$> vectorOf 32 (chooseInt 0 255)

-- | One key, threshold 1.
genKeys :: Gen Keys
genKeys = genKeysN 1 1

-- | `n` keys with threshold `t`.
genKeysN :: Int -> Int -> Gen Keys
genKeysN n t = { pairs: _, threshold: t } <$> vectorOf n genPair

-- | The CESR form of a public key.
pubKey :: KeyPair -> String
pubKey kp = Cesr.encode { code: Ed25519PubKey, raw: kp.publicKey }

-- | The next-key commitment to a key.
commit :: KeyPair -> String
commit kp = fromRight "" (commitKey (pubKey kp))

sigOf :: Uint8Array -> Event -> String
sigOf sk e =
  Cesr.encode
    { code: Ed25519Sig, raw: NaCl.sign (encodeUtf8 (eventText e)) sk }

-- | Sign with every pair, index = position.
signWith :: Array KeyPair -> Event -> SignedEvent
signWith pairs e =
  { event: e
  , signatures: Array.mapWithIndex
      (\i kp -> { index: i, signature: sigOf kp.secretKey e })
      pairs
  }

-- | Sign with chosen indices and pairs.
signIdx :: Array (Tuple Int KeyPair) -> Event -> SignedEvent
signIdx ips e =
  { event: e
  , signatures: map
      (\(Tuple i kp) -> { index: i, signature: sigOf kp.secretKey e })
      ips
  }

-- | What a founder's inception says of itself.
foundPurpose :: Json
foundPurpose = obj [ Tuple "t" (fromString "found") ]

-- | What the inception of an identity made for group `g` says.
joinPurpose :: String -> Json
joinPurpose g = obj [ Tuple "group" (fromString g), Tuple "t" (fromString "join") ]

-- | A founder's KEL holding only its inception.
incept :: Keys -> Keys -> Ident
incept = inceptN identity

-- | The KEL of an identity made for this group, holding only its inception.
joining :: String -> Keys -> Keys -> Ident
joining g cur nxt = (inceptAs [ joinPurpose g ] cur nxt) { home = g }

-- | A KEL holding only an inception with these anchors.
inceptAs :: Array Json -> Keys -> Keys -> Ident
inceptAs anchors cur = inceptWith (map (withQuantum cur) anchors) identity cur

-- | The ML-KEM public key made from the seed of a signing key, as an
-- | identity writes it.
quantumText :: KeyPair -> String
quantumText kp =
  base64Url (quantumOf (fromArray (Array.take 32 (toArray kp.secretKey))))

-- | The same anchor, holding the ML-KEM key of the first signing key too,
-- | when it is an object.
withQuantum :: Keys -> Json -> Json
withQuantum keys anchor' = case toObject anchor', Array.head keys.pairs of
  Just o, Just kp -> fromObject (Object.insert "quantum" (fromString (quantumText kp)) o)
  _, _ -> anchor'

-- | A founder's inception, its fields changed before the SAID is computed.
inceptN :: (Event -> Event) -> Keys -> Keys -> Ident
inceptN f cur = inceptWith [ withQuantum cur foundPurpose ] f cur

inceptWith :: Array Json -> (Event -> Event) -> Keys -> Keys -> Ident
inceptWith anchors f cur nxt =
  let
    e = resaid $ f $ sized $ mkInception
      { keys: map pubKey cur.pairs
      , signingThreshold: cur.threshold
      , nextKeys: map commit nxt.pairs
      , nextThreshold: nxt.threshold
      , config: []
      , anchors: map anchor anchors
      }
    se = signWith cur.pairs e
  in
    { prefix: eventDigest e
    , events: [ se ]
    , sn: 0
    , tip: eventDigest e
    , current: cur
    , next: nxt
    , home: eventDigest e
    }
  where
  -- the version states the length of the bytes that are signed
  sized = case _ of
    Inception d ->
      let
        blank = d
          { version = versionPlaceholder
          , digest = saidPlaceholder
          , prefix = saidPlaceholder
          }
      in
        Inception d
          { version = mkVersion (byteLength (eventText (Inception blank))) }
    other -> other

-- | Rotate to the committed keys, committing to `nxt`.
rotate :: Keys -> Ident -> Tuple SignedEvent Ident
rotate nxt id = rotateAs anchors nxt id
  where
  anchors = map (\kp -> obj [ Tuple "quantum" (fromString (quantumText kp)) ])
    (Array.take 1 id.next.pairs)

-- | Rotate with these anchors and no others.
rotateAs :: Array Json -> Keys -> Ident -> Tuple SignedEvent Ident
rotateAs anchors nxt id =
  let
    revealed = id.next
    e = resaid $ mkRotation
      { prefix: id.prefix
      , sequenceNumber: id.sn + 1
      , priorDigest: id.tip
      , keys: map pubKey revealed.pairs
      , signingThreshold: revealed.threshold
      , nextKeys: map commit nxt.pairs
      , nextThreshold: nxt.threshold
      , anchors: map anchor anchors
      }
    se = signWith revealed.pairs e
  in
    Tuple se (withEvent se id) { current = revealed, next = nxt }

-- | Interact with these anchors, signed by the current keys.
interact :: Array Json -> Ident -> Tuple SignedEvent Ident
interact anchors = interactText (map canonical anchors)

-- | Interact with anchors given as the text to be signed.
interactText :: Array String -> Ident -> Tuple SignedEvent Ident
interactText texts id =
  let
    e = interaction
      { prefix: id.prefix
      , sequenceNumber: id.sn + 1
      , priorDigest: id.tip
      , anchors: map fromString texts
      }
    se = signWith id.current.pairs e
  in
    Tuple se (withEvent se id)

-- | Append a signed event as the new tip.
withEvent :: SignedEvent -> Ident -> Ident
withEvent se id =
  id
    { events = Array.snoc id.events se
    , sn = eventSequenceNumber se.event
    , tip = eventDigest se.event
    }

-- | The last event of an identity's KEL.
lastEvent :: Ident -> SignedEvent
lastEvent id = fromMaybe
  ( signWith []
      ( Receipt
          { version: "", digest: "", prefix: "", sequenceNumber: 0 }
      )
  )
  (Array.last id.events)

-- | Recompute the declared size, `d` and an inception's `i` when it was the
-- | SAID, over the event as it stands.
resaid :: Event -> Event
resaid = sizedAs 0

-- | The same, declaring so many bytes more than it has.
sizedAs :: Int -> Event -> Event
sizedAs more event = resaidOnly case event of
  Inception d -> Inception d { version = size }
  Rotation d -> Rotation d { version = size }
  Interaction d -> Interaction d { version = size }
  other -> other
  where
  -- digests and version strings always have the same length
  size = mkVersion (more + byteLength (eventText event))

resaidOnly :: Event -> Event
resaidOnly = case _ of
  Inception d ->
    let
      self = d.prefix == d.digest
      ph = d { digest = saidPlaceholder, prefix = saidPlaceholder }
      said = computeSaid (eventText (Inception ph))
    in
      Inception d { digest = said, prefix = if self then said else d.prefix }
  Rotation d ->
    Rotation d
      { digest = computeSaid
          (eventText (Rotation d { digest = saidPlaceholder }))
      }
  Interaction d ->
    Interaction d
      { digest = computeSaid
          (eventText (Interaction d { digest = saidPlaceholder }))
      }
  other -> other

obj :: Array (Tuple String Json) -> Json
obj = fromObject <<< Object.fromFoldable

-- | The time the scenarios that need no server sign with.
testTime :: BigInt
testTime = BigInt.fromInt 1000

-- | A genesis at 'testTime' with the scenario settings.
genesisAnchor :: Json
genesisAnchor = genesisAnchorAt testKey testTime

-- | The key of the server the scenarios are on, and that of another.
testKey :: String
testKey = "DOpKbGPinFIKvvVQexMuxfmVR3auvr57kkIe6mkURtIs"

otherKey :: String
otherKey = "DBOY9ixtGkV8UbpqS189vS9p_KkyFiGNyJl-QWvRfZPK"

-- | `{"payload": {"config": c, "server": k, "t": "genesis"}, "time": t}`, the group
-- | remembering a signer for longer than any scenario runs.
genesisAnchorAt :: String -> BigInt -> Json
genesisAnchorAt key = genesisWith (configJ 1000000000.0 600.0) key

-- | A genesis with these settings.
genesisWith :: Json -> String -> BigInt -> Json
genesisWith config key time = obj
  [ Tuple "payload"
      (obj [ Tuple "config" config, Tuple "server" (fromString key), Tuple "t" (fromString "genesis") ])
  , Tuple "time" (fromNumber (BigInt.toNumber time))
  ]

-- | `{"group": g, "payload": pl, "prev": h, "time": t}`
actionAnchor :: BigInt -> String -> String -> Json -> Json
actionAnchor time g h pl = obj
  [ Tuple "group" (fromString g)
  , Tuple "payload" pl
  , Tuple "prev" (fromString h)
  , Tuple "time" (fromNumber (BigInt.toNumber time))
  ]

configJ :: Number -> Number -> Json
configJ silence wait = obj
  [ Tuple "silence" (fromNumber silence)
  , Tuple "threshold"
      ( obj
          [ Tuple "den" (fromNumber 2.0)
          , Tuple "num" (fromNumber 1.0)
          , Tuple "t" (fromString "moreThan")
          ]
      )
  , Tuple "wait" (fromNumber wait)
  ]

memberP :: String -> String -> Json
memberP t x = obj [ Tuple "member" (fromString x), Tuple "t" (fromString t) ]

addP :: String -> Json
addP = memberP "add"

proposeP :: Json -> Json
proposeP m = obj [ Tuple "mutation" m, Tuple "t" (fromString "propose") ]

-- | An admin's word that the checkpoint of this action has this print.
vouchP :: String -> String -> Json
vouchP at print = obj [ Tuple "at" (fromString at), Tuple "print" (fromString print), Tuple "t" (fromString "vouch") ]

-- | An admin's word that the group comes to this address, with this key.
comeP :: String -> String -> Json
comeP to key = obj [ Tuple "key" (fromString key), Tuple "t" (fromString "come"), Tuple "to" (fromString to) ]

approveP :: String -> Json
approveP i = obj [ Tuple "proposal" (fromString i), Tuple "t" (fromString "approve") ]

removeM :: String -> Json
removeM = memberP "remove"

grantM :: String -> Json
grantM = memberP "grant"

revokeM :: String -> Json
revokeM = memberP "revoke"

electM :: String -> Json
electM = memberP "elect"

configureM :: Json -> Json
configureM c = obj [ Tuple "config" c, Tuple "t" (fromString "configure") ]

leaveP :: Json
leaveP = obj [ Tuple "t" (fromString "leave") ]

presentP :: Json
presentP = obj [ Tuple "t" (fromString "present") ]

appP :: Json -> Json
appP d = obj [ Tuple "data" d, Tuple "t" (fromString "app") ]

digestOf :: SignedEvent -> String
digestOf se = eventDigest se.event

snOf :: SignedEvent -> Int
snOf se = eventSequenceNumber se.event

-- | The prefix of an identity.
signer :: Ident -> String
signer id = id.prefix
