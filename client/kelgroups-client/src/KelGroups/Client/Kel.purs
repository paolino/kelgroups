-- | Member KELs as the client holds them: the wire form of a signed
-- | event (as `KelGroups.Kel.Codec` on the server) and the KERI rule of
-- | `KelGroups.Kel`, re-checked locally on every fetched KEL.
-- |
-- | A `ValidatedKel` is built only here, by `validateKel` from a whole
-- | KEL or by `extendKel` from a validated KEL and the events after its
-- | tip. Every event it holds was accepted by the rule against the
-- | events before it:
-- |
-- | * `d` is the SAID of the event; an inception's `i` is its `d` and
-- |   its `s` is 0;
-- | * a later event extends the tip: `i` is the prefix, `p` the tip
-- |   digest, `s` the tip's `s` + 1;
-- | * inception and rotation commit to next keys (`n` non-empty,
-- |   1 <= `nt` <= |`n`|) with 1 <= `kt` <= |`k`|, and a rotation's `k`
-- |   reveals exactly the previous commitment;
-- | * signatures are canonical Ed25519 signatures at distinct indices of
-- |   canonical Ed25519 keys, valid over the canonical serialization, at
-- |   least the threshold of them: an inception and a rotation by their
-- |   own keys (a rotation also meets the prior `nt`), an interaction by
-- |   the current keys;
-- | * no witnesses.
-- |
-- | Events missing before an event (its `s` past the tip's successor
-- | and its `p` not the tip) are a `Gap` naming that `p`.
-- |
-- | An event's anchors are held as their text, each a JSON string value
-- | holding the anchor exactly as it is signed: what is read from the wire
-- | is verified over the bytes that were read, and what is written is
-- | signed over the bytes that will be sent. `anchor` makes one from a
-- | value.
module KelGroups.Client.Kel
  ( Prefix
  , Digest
  , SyncRefusal(..)
  , ValidatedKel
  , kelPrefix
  , kelHome
  , kelIntroduction
  , Purpose(..)
  , purposeAnchor
  , kelQuantumFor
  , inception
  , kelEvents
  , isDigest
  , kelTip
  , kelSn
  , kelKeys
  , kelEveryKey
  , kelThreshold
  , validateKel
  , everyHistory
  , extendKel
  , decodeSignedEvent
  , encodeSignedEvent
  , wireBytes
  , anchor
  , anchorText
  , eventText
  , interaction
  , canonical
  , ownedKey
  , signaturesMeet
  , newerKindReason
  ) where

import Prelude

import Control.Monad.Rec.Class (Step(..), tailRec)
import Data.Argonaut.Core
  ( Json
  , fromArray
  , fromNumber
  , fromObject
  , fromString
  , stringify
  , toString
  )
import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Either (Either(..), hush, isLeft, note)
import Data.Int as Int
import Data.Maybe (Maybe(..), isJust)
import Data.String as String
import Data.String.CodeUnits (toCharArray)
import Data.Traversable (sequence, traverse)
import Data.Tuple (Tuple(..))
import FFI.Blake3 as Blake3
import FFI.KeyBytes as KeyBytes
import FFI.TextEncoder (byteLength, encodeUtf8)
import FFI.TweetNaCl as NaCl
import Foreign.Object (Object)
import Foreign.Object as Object
import JS.BigInt as BigInt
import KelGroups.Client.Exact as Exact
import KelGroups.Client.Exact
  ( Exact
  , exactArray
  , exactInteger
  , exactObject
  , exactRaw
  , exactString
  )
import KelGroups.Client.Locked (isQuantumKey)
import Keri.Cesr.Decode as CesrDecode
import Keri.Cesr.DerivationCode (DerivationCode(..), identifyCode, totalLength)
import Keri.Cesr.Encode as CesrEncode
import Keri.Crypto.Digest (computeSaid, saidPlaceholder)
import Keri.Event (Event(..), eventDigest, eventPrefix, eventSequenceNumber)
import Keri.Event.Serialize (serializeEvent)
import Keri.Event.Version (intToHex, mkVersion, versionPlaceholder)
import Keri.Kel (SignedEvent)
import Keri.KeyState.PreRotation (verifyCommitment)

-- | A member identifier: the SAID of its inception.
type Prefix = String

-- | The digest (SAID) of an event.
type Digest = String

-- | Why a sync produced no view. Nothing is signed or sent after one.
data SyncRefusal
  = KelInvalid { prefix :: Prefix, s :: Int, reason :: String }
  | Gap { missing :: Digest }
  | NotOnLine { digest :: Digest }
  | RuleViolation { digest :: Digest, class :: String }
  | HistoryRewritten { prefix :: Prefix, s :: Int }
  | NotSigner { prefix :: Prefix }
  | Transport { status :: Int, detail :: String }
  -- | The event holds a key or a signature of a kind this program does not
  -- | know: a newer program made it.
  | NewerKind { prefix :: Prefix, s :: Int }

derive instance eqSyncRefusal :: Eq SyncRefusal

instance showSyncRefusal :: Show SyncRefusal where
  show = case _ of
    KelInvalid r -> "KelInvalid " <> show r
    Gap r -> "Gap " <> show r
    NotOnLine r -> "NotOnLine " <> show r
    RuleViolation r -> "RuleViolation " <> show r
    HistoryRewritten r -> "HistoryRewritten " <> show r
    NotSigner r -> "NotSigner " <> show r
    Transport r -> "Transport " <> show r
    NewerKind r -> "NewerKind " <> show r

-- | A member KEL accepted by the KERI rule, oldest event first.
newtype ValidatedKel = ValidatedKel
  { prefix :: Prefix
  , events :: Array SignedEvent
  , tip :: Digest
  , sn :: Int
  , keys :: Array String
  , threshold :: Int
  , nextKeys :: Array String
  , nextThreshold :: Int
  , home :: Prefix
  , introduction :: Maybe Digest
  }

instance eqValidatedKel :: Eq ValidatedKel where
  eq (ValidatedKel a) (ValidatedKel b) =
    a.prefix == b.prefix
      && a.tip == b.tip
      && a.sn == b.sn
      && a.keys == b.keys
      && a.threshold == b.threshold
      && a.nextKeys == b.nextKeys
      && a.nextThreshold == b.nextThreshold
      && a.home == b.home
      && a.introduction == b.introduction
      && map wireBytes a.events == map wireBytes b.events

instance showValidatedKel :: Show ValidatedKel where
  show (ValidatedKel k) =
    "ValidatedKel " <> k.prefix <> " s=" <> show k.sn <> " tip=" <> k.tip

kelPrefix :: ValidatedKel -> Prefix
kelPrefix (ValidatedKel k) = k.prefix

-- | The signed events, oldest first.
kelEvents :: ValidatedKel -> Array SignedEvent
kelEvents (ValidatedKel k) = k.events

-- | Lean `tip`: the digest of the last event.
kelTip :: ValidatedKel -> Digest
kelTip (ValidatedKel k) = k.tip

-- | The `s` of the tip.
kelSn :: ValidatedKel -> Int
kelSn (ValidatedKel k) = k.sn

-- | The controlling keys.
kelKeys :: ValidatedKel -> Array String
kelKeys (ValidatedKel k) = k.keys

-- | Every controlling key the identity has had.
kelEveryKey :: ValidatedKel -> Array String
kelEveryKey (ValidatedKel k) = Array.concatMap (revealed <<< _.event) k.events
  where
  revealed = case _ of
    Inception d -> d.keys
    Rotation d -> d.keys
    _ -> []

-- | The signing threshold of the controlling keys.
kelThreshold :: ValidatedKel -> Int
kelThreshold (ValidatedKel k) = k.threshold

-- | The group the identity takes part in: the one its inception names,
-- | or the one it founds, whose identifier is its own.
kelHome :: ValidatedKel -> Prefix
kelHome (ValidatedKel k) = k.home

-- | The digest of the introduction its inception holds, if any.
kelIntroduction :: ValidatedKel -> Maybe Digest
kelIntroduction (ValidatedKel k) = k.introduction

-- | The ML-KEM public key that was written with this signing key: by the
-- | first inception or rotation that has it as its first key. What is written
-- | goes with the first key of its event alone.
kelQuantumFor :: ValidatedKel -> String -> Maybe String
kelQuantumFor (ValidatedKel k) signing = Array.findMap (written <<< _.event) k.events
  where
  written = case _ of
    Inception d | Array.head d.keys == Just signing -> quantumIn d.anchors
    Rotation d | Array.head d.keys == Just signing -> quantumIn d.anchors
    _ -> Nothing

-- | The ML-KEM public key in the one anchor of an inception or a rotation:
-- | 1184 bytes in base64url, in the one way there is to write them, that are
-- | a key by the check of FIPS 203.
quantumIn :: Array Json -> Maybe String
quantumIn = case _ of
  [ held ] -> do
    o <- hush (Exact.parseExact (anchorText held)) >>= exactObject
    t <- Object.lookup "quantum" o >>= exactString
    -- 394 groups of four characters and two bytes more
    if
      String.length t == 1579 && Array.all base64url (toCharArray t)
        && Array.elem (String.drop 1578 t) canonicalEnds
        && isQuantumKey t then Just t
    else Nothing
  _ -> Nothing
  where
  -- The last character holds four bits and two zeros
  canonicalEnds =
    [ "A", "E", "I", "M", "Q", "U", "Y", "c", "g", "k", "o", "s", "w", "0", "4", "8" ]

-- | Whether a rotation's anchors are its ML-KEM key and nothing else.
writesKeyOnly :: Array Json -> Boolean
writesKeyOnly anchors = isJust (quantumIn anchors) && case anchors of
  [ held ] ->
    map Object.size (hush (Exact.parseExact (anchorText held)) >>= exactObject)
      == Just 1
  _ -> false

-- --------------------------------------------------------
-- What an inception says
-- --------------------------------------------------------

-- | What an identity is for: to found a group, or to take part in the
-- | group named. One of the two is the whole of its inception's anchor.
data Purpose = Found | Join Digest

derive instance Eq Purpose

instance Show Purpose where
  show = case _ of
    Found -> "Found"
    Join g -> "Join " <> show g

-- | `{"t": "found"}` or `{"group": g, "t": "join"}`, either with the
-- | digest of an introduction, and each with the member's ML-KEM public
-- | key in base64url.
purposeAnchor :: Purpose -> Maybe Digest -> String -> Json
purposeAnchor purpose introduction quantum =
  fromObject $ Object.fromFoldable $ said <> shown <> key
  where
  key = [ Tuple "quantum" (fromString quantum) ]
  said = case purpose of
    Found -> [ Tuple "t" (fromString "found") ]
    Join g -> [ Tuple "group" (fromString g), Tuple "t" (fromString "join") ]
  shown = case introduction of
    Just d -> [ Tuple "introduction" (fromString d) ]
    Nothing -> []

-- | Lean `purpose`: what the anchors of an inception say, when they are
-- | one anchor saying that and nothing else.
purposeOf
  :: Array Json -> Maybe { purpose :: Purpose, introduction :: Maybe Digest }
purposeOf = case _ of
  [ held ] -> do
    o <- hush (Exact.parseExact (anchorText held)) >>= exactObject
    t <- Object.lookup "t" o >>= exactString
    purpose <- case t of
      "found" -> Just Found
      "join" -> Join <$> (Object.lookup "group" o >>= digest)
      _ -> Nothing
    introduction <- traverse digest (Object.lookup "introduction" o)
    let
      -- What is in `quantum` is judged apart, to have its own refusal
      labels = 1
        + (if purpose == Found then 0 else 1)
        + (if isJust introduction then 1 else 0)
        + (if isJust (Object.lookup "quantum" o) then 1 else 0)
    if Object.size o == labels then Just { purpose, introduction }
    else Nothing
  _ -> Nothing
  where
  digest json = do
    d <- exactString json
    _ <- canonical Blake2bDigest d
    pure d

-- | The inception of an identity, saying what it is for: to be signed
-- | by its keys. Its identifier is its digest, over `eventText`.
inception
  :: { purpose :: Purpose
     , introduction :: Maybe Digest
     , keys :: Array String
     , signingThreshold :: Int
     , nextKeys :: Array String
     , nextThreshold :: Int
     -- | The ML-KEM public key of the first signing key, in base64url
     , quantum :: String
     }
  -> Event
inception c =
  Inception versioned { digest = said, prefix = said }
  where
  blank =
    { version: versionPlaceholder
    , digest: saidPlaceholder
    , prefix: saidPlaceholder
    , sequenceNumber: 0
    , signingThreshold: c.signingThreshold
    , keys: c.keys
    , nextThreshold: c.nextThreshold
    , nextKeys: c.nextKeys
    , witnessThreshold: 0
    , witnesses: []
    , config: []
    , anchors: [ anchor (purposeAnchor c.purpose c.introduction c.quantum) ]
    }
  versioned = blank
    { version = mkVersion (byteLength (eventText (Inception blank))) }
  said = computeSaid (eventText (Inception versioned))

-- | What is said of a history that holds something of a newer kind.
newerKindReason :: String
newerKindReason =
  "holds a kind of key this program does not know, so it cannot say whether it is right; a newer version may"

-- | Whether the text is written as CESR writes a key, a digest or a
-- | signature, with a code this program does not know: a newer program
-- | made it. What is written otherwise, or with a known code and badly, is
-- | not of a newer kind but wrong.
ofNewerKind :: String -> Boolean
ofNewerKind t =
  t /= ""
    && String.length t `mod` 4 == 0
    && Array.all base64url (toCharArray t)
    && isLeft (identifyCode t)

-- | The keys of a server that a group anchor names: of the founding, of a
-- | proposed move and of a proposed new key.
serverKeysIn :: Json -> Array String
serverKeysIn a = Array.fromFoldable (hush (Exact.parseExact (anchorText a))) >>= \read ->
  do
    payload <- under "payload" read
    at <- [ payload ] <> under "mutation" payload
    name <- [ "server", "key" ]
    Array.mapMaybe exactString (under name at)
  where
  under name v =
    Array.fromFoldable (exactObject v >>= Object.lookup name)

-- | Every key and signature of the event is of a kind this program knows.
knownKinds :: Prefix -> Int -> Array String -> Either SyncRefusal Unit
knownKinds prefix s texts =
  when (Array.any ofNewerKind texts) $ Left (NewerKind { prefix, s })

-- | Validate a whole KEL, inception first.
validateKel :: Array SignedEvent -> Either SyncRefusal ValidatedKel
validateKel events = case Array.uncons events of
  Nothing -> Left (KelInvalid { prefix: "", s: 0, reason: "empty" })
  Just { head, tail } -> host head >>= \kel -> appendAll kel tail
  where
  appendAll kel rest = tailRec go { kel, i: 0 }
    where
    go { kel: k, i } = case Array.index rest i of
      Nothing -> Done (Right k)
      Just se -> case appendEvent k se of
        Left r -> Done (Left r)
        Right k' -> Loop { kel: k', i: i + 1 }

-- | Extend a validated KEL with the events after its tip. Any event
-- | that does not extend it or breaks the rule refuses the whole
-- | suffix as `HistoryRewritten`, except one of a newer kind, which is
-- | said to be that; the validated KEL is unchanged.
extendKel :: ValidatedKel -> Array SignedEvent -> Either SyncRefusal ValidatedKel
extendKel kel suffix = tailRec go { k: kel, i: 0 }
  where
  go { k, i } = case Array.index suffix i of
    Nothing -> Done (Right k)
    Just se -> case appendEvent k se of
      Left newer@(NewerKind _) -> Done (Left newer)
      Left _ ->
        Done $ Left $ HistoryRewritten
          { prefix: kelPrefix kel, s: eventSequenceNumber se.event }
      Right k' -> Loop { k: k', i: i + 1 }

-- --------------------------------------------------------
-- The KERI rule
-- --------------------------------------------------------

-- | Lean `host`: a KEL from a valid inception. A first event that is
-- | not an inception but sits past `s` 0 is a gap: the events before
-- | it, the inception included, are missing.
host :: SignedEvent -> Either SyncRefusal ValidatedKel
host se = case se.event of
  Inception d -> do
    let refuse = invalid d.prefix d.sequenceNumber
    unless (saidOk se.event) $ refuse "saidMismatch"
    unless (d.prefix == d.digest) $ refuse "prefixNotSaid"
    unless (d.sequenceNumber == 0) $ refuse "inceptionNotFirst"
    establishment refuse d.keys d.signingThreshold d.nextKeys d.nextThreshold
      (d.witnessThreshold == 0 && Array.null d.witnesses)
    unless (signaturesHold d.keys d.signingThreshold (eventText se.event) se.signatures)
      $ refuse "invalidSignatures"
    -- the kind comes right after the signatures: what a newer program writes
    -- beside a new key it may write in a new way
    knownKinds d.prefix d.sequenceNumber (d.keys <> d.nextKeys)
    said <- case purposeOf d.anchors of
      Just x -> Right x
      Nothing -> invalid d.prefix d.sequenceNumber "noGroupNamed"
    unless (asKeriWrites se.event) $ refuse "notAsKeriWrites"
    unless (isJust (quantumIn d.anchors)) $ refuse "noQuantumKey"
    pure $ ValidatedKel
      { prefix: d.prefix
      , events: [ se ]
      , tip: d.digest
      , sn: 0
      , keys: d.keys
      , threshold: d.signingThreshold
      , nextKeys: d.nextKeys
      , nextThreshold: d.nextThreshold
      , home: case said.purpose of
          Found -> d.prefix
          Join g -> g
      , introduction: said.introduction
      }
  Rotation d | d.sequenceNumber > 0 -> Left (Gap { missing: d.priorDigest })
  Interaction d | d.sequenceNumber > 0 -> Left (Gap { missing: d.priorDigest })
  other -> invalid (eventPrefix other) (eventSequenceNumber other) "unexpectedEventKind"

-- | Append a rotation (Lean `rotate`) or an interaction, signed by the
-- | current keys.
appendEvent :: ValidatedKel -> SignedEvent -> Either SyncRefusal ValidatedKel
appendEvent kel@(ValidatedKel k) se = case se.event of
  Rotation d -> do
    let refuse = invalid k.prefix d.sequenceNumber
    unless (saidOk se.event) $ refuse "saidMismatch"
    extendsTip kel refuse d.prefix d.priorDigest d.sequenceNumber
    establishment refuse d.keys d.signingThreshold d.nextKeys d.nextThreshold
      ( d.witnessThreshold == 0
          && Array.null d.witnessesAdded
          && Array.null d.witnessesRemoved
      )
    unless (reveals k.nextKeys d.keys) $ refuse "commitmentNotRevealed"
    let msg = eventText se.event
    unless
      ( signaturesHold d.keys d.signingThreshold msg se.signatures
          && signaturesHold d.keys k.nextThreshold msg se.signatures
      )
      $ refuse "invalidSignatures"
    knownKinds k.prefix d.sequenceNumber (d.keys <> d.nextKeys)
    unless (asKeriWrites se.event) $ refuse "notAsKeriWrites"
    unless (writesKeyOnly d.anchors) $ refuse "noQuantumKey"
    pure $ ValidatedKel k
      { events = Array.snoc k.events se
      , tip = d.digest
      , sn = d.sequenceNumber
      , keys = d.keys
      , threshold = d.signingThreshold
      , nextKeys = d.nextKeys
      , nextThreshold = d.nextThreshold
      }
  Interaction d -> do
    let refuse = invalid k.prefix d.sequenceNumber
    unless (saidOk se.event) $ refuse "saidMismatch"
    extendsTip kel refuse d.prefix d.priorDigest d.sequenceNumber
    unless (signaturesMeet k.keys k.threshold (eventText se.event) se.signatures)
      $ refuse "invalidSignatures"
    knownKinds k.prefix d.sequenceNumber (d.anchors >>= serverKeysIn)
    unless (asKeriWrites se.event) $ refuse "notAsKeriWrites"
    pure $ ValidatedKel k
      { events = Array.snoc k.events se
      , tip = d.digest
      , sn = d.sequenceNumber
      }
  other -> invalid k.prefix (eventSequenceNumber other) "unexpectedEventKind"

-- | All the histories of a file or a group, or why not. One that is only
-- | newer does not hide a fault in another: the fault is what is said.
everyHistory
  :: forall a. Array (Either SyncRefusal a) -> Either SyncRefusal (Array a)
everyHistory read = case Array.find faulty read of
  Just (Left refusal) -> Left refusal
  _ -> sequence read
  where
  faulty = case _ of
    Left (NewerKind _) -> false
    Left _ -> true
    Right _ -> false

invalid :: forall a. Prefix -> Int -> String -> Either SyncRefusal a
invalid prefix s reason = Left (KelInvalid { prefix, s, reason })

-- | `i`, `p` and `s` extend the tip; events missing before this one
-- | (its `s` past the successor, its `p` not the tip) are a gap.
extendsTip
  :: ValidatedKel
  -> (String -> Either SyncRefusal Unit)
  -> Prefix
  -> Digest
  -> Int
  -> Either SyncRefusal Unit
extendsTip (ValidatedKel k) refuse prefix prior s = do
  unless (prefix == k.prefix) $ refuse "foreignPrefix"
  when (prior /= k.tip && s > k.sn + 1) $ Left (Gap { missing: prior })
  unless (prior == k.tip && s == k.sn + 1) $ refuse "notTipSuccessor"

-- | Thresholds, mandatory next-key commitment, no witnesses.
establishment
  :: (String -> Either SyncRefusal Unit)
  -> Array String
  -> Int
  -> Array String
  -> Int
  -> Boolean
  -> Either SyncRefusal Unit
establishment refuse keys kt next nt noWitnesses = do
  when (Array.null next || nt < 1) $ refuse "missingNextCommitment"
  unless (kt >= 1 && kt <= Array.length keys && nt <= Array.length next)
    $ refuse "thresholdOutOfRange"
  unless noWitnesses $ refuse "witnessesPresent"

-- | KERI programs write an event again from what they read in it, and refuse
-- | it when the bytes differ. So its size is the one it declares, and its
-- | anchors hold nothing that they write in another way: only whole numbers
-- | of up to 4300 digits, and texts without a backspace or a form feed.
asKeriWrites :: Event -> Boolean
asKeriWrites e = case e of
  Inception d -> sized d.version && Array.null d.config && plain d.anchors
  Rotation d -> sized d.version && plain d.anchors
  Interaction d -> sized d.version && plain d.anchors
  Receipt _ -> false
  where
  sized version = version == mkVersion (byteLength (eventText e))
  plain = Array.all (Exact.plain <<< anchorText)

-- | The revealed keys are exactly the committed ones, in order.
reveals :: Array String -> Array String -> Boolean
reveals commitments revealed =
  Array.length commitments == Array.length revealed
    && Array.all identity (Array.zipWith committed revealed commitments)
  where
  -- The promise is the digest of the key's text, so it can be checked for
  -- a key of a newer kind too
  committed key c
    | ofNewerKind key = promise key == c
    | otherwise = isJust (canonical Ed25519PubKey key) && verifyCommitment key c
  promise key =
    CesrEncode.encode
      { code: Blake2bDigest, raw: Blake3.hash (encodeUtf8 key) }

-- | `d` is the SAID of the event: recomputed with `d` (and an
-- | inception's `i`) set to the placeholder.
saidOk :: Event -> Boolean
saidOk e = computeSaid (eventText (placeholder e)) == eventDigest e
  where
  placeholder = case _ of
    Inception d -> Inception d { digest = saidPlaceholder, prefix = saidPlaceholder }
    Rotation d -> Rotation d { digest = saidPlaceholder }
    Interaction d -> Interaction d { digest = saidPlaceholder }
    Receipt d -> Receipt d { digest = saidPlaceholder }

-- | Every signature is a canonical Ed25519 signature at a distinct
-- | index of an Ed25519 key that only its owner signs for and verifies over
-- | the message, and there are at least `threshold` of them.
signaturesMeet
  :: Array String -> Int -> String -> Array { index :: Int, signature :: String } -> Boolean
signaturesMeet keys threshold msg sigs =
  Array.length sigs >= threshold
    && Array.length (Array.nub (map _.index sigs)) == Array.length sigs
    && Array.all valid sigs
  where
  bytes = encodeUtf8 msg
  valid { index, signature } = case Array.index keys index of
    Nothing -> false
    Just key -> case ownedKey key, theOneSignature signature of
      Just k, Just s -> NaCl.verify bytes s k
      _, _ -> false

-- | `signaturesMeet` for an event that brings its keys: a signature at the
-- | place of a key of a newer kind cannot be checked, and counts. With a key
-- | this program knows, any signature that does not verify is a wrong one.
-- | Never enough to accept an event: a key of a newer kind refuses it after.
signaturesHold
  :: Array String -> Int -> String -> Array { index :: Int, signature :: String } -> Boolean
signaturesHold keys threshold msg sigs =
  Array.length sigs >= threshold
    && Array.length (Array.nub (map _.index sigs)) == Array.length sigs
    && Array.all holds sigs
  where
  holds { index, signature } = case Array.index keys index of
    Nothing -> false
    Just key ->
      ofNewerKind key
        || signaturesMeet [ key ] 1 msg [ { index: 0, signature } ]

-- | The raw bytes of an Ed25519 key, when nobody signs for it without its
-- | secret. For the eight points of small order anybody can. A point written
-- | in another way than its own, with a number not below the field's, is
-- | refused too. As `ownedKey` of the server.
ownedKey :: String -> Maybe Uint8Array
ownedKey t = do
  raw <- canonical Ed25519PubKey t
  let y = numberOf (KeyBytes.toArray raw)
  if y < field && not (Array.elem y small) then Just raw else Nothing
  where
  -- The first digit has the side of the point besides: the points of small
  -- order are there with both
  numberOf bytes = case Array.uncons (Array.reverse bytes) of
    Just { head, tail } -> Array.cons (head `mod` 128) tail
    Nothing -> []
  field = [ 127 ] <> Array.replicate 30 255 <> [ 237 ]
  small =
    [ Array.replicate 32 0
    , Array.replicate 31 0 <> [ 1 ]
    , [ 127 ] <> Array.replicate 30 255 <> [ 236 ]
    , [ 122, 3, 172, 146, 119, 253, 199, 78, 198, 204, 57, 44, 250, 83, 32, 42, 15, 103, 16, 13, 118, 11, 60, 186, 79, 216, 77, 61, 112, 106, 23, 199 ]
    , [ 5, 252, 83, 109, 136, 2, 56, 177, 57, 51, 198, 211, 5, 172, 223, 213, 240, 152, 239, 242, 137, 244, 195, 69, 176, 39, 178, 194, 143, 149, 232, 38 ]
    ]

-- | The raw bytes of an Ed25519 signature. Its second half is a number below
-- | the order of the group: with the order added it would verify as well, and
-- | anybody could make a second signature from the first.
theOneSignature :: String -> Maybe Uint8Array
theOneSignature t = do
  raw <- canonical Ed25519Sig t
  if Array.reverse (Array.drop 32 (KeyBytes.toArray raw)) < order then Just raw else Nothing
  where
  order = [ 16 ] <> Array.replicate 15 0
    <> [ 20, 222, 249, 222, 162, 247, 156, 214, 88, 18, 99, 26, 92, 245, 211, 237 ]

-- | Whether this is written as digests are.
isDigest :: String -> Boolean
isDigest = isJust <<< canonical Blake2bDigest

-- | The raw bytes of a primitive of this code in canonical CESR.
canonical :: DerivationCode -> String -> Maybe Uint8Array
canonical code t
  | String.length t /= totalLength code = Nothing
  | not (Array.all base64url (toCharArray t)) = Nothing
  | otherwise = case CesrDecode.decode t of
      Right p | p.code == code && CesrEncode.encode p == t -> Just p.raw
      _ -> Nothing

base64url :: Char -> Boolean
base64url c =
  (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')
    || c == '-'
    || c == '_'

-- --------------------------------------------------------
-- Wire form
-- --------------------------------------------------------

-- | An anchor as the client's events hold it: the canonical text of the
-- | value.
anchor :: Json -> Json
anchor = fromString <<< Exact.canonical

-- | The text an event holds for an anchor.
anchorText :: Json -> String
anchorText a = case toString a of
  Just t -> t
  Nothing -> Exact.canonical a

-- | The canonical serialization of an event, its anchors written as the
-- | texts it holds.
eventText :: Event -> String
eventText e = case e of
  Inception d -> withAnchors d.anchors (Inception d { anchors = [] })
  Rotation d -> withAnchors d.anchors (Rotation d { anchors = [] })
  Interaction d -> withAnchors d.anchors (Interaction d { anchors = [] })
  Receipt _ -> serializeEvent e
  where
  -- `a` is the last label of every event that has it
  withAnchors anchors bare =
    let
      written = serializeEvent bare
    in
      String.take (String.length written - 3) written
        <> "["
        <> String.joinWith "," (map anchorText anchors)
        <> "]}"

-- | An interaction holding these anchors: keri-purs `mkInteraction` over
-- | `eventText`.
interaction
  :: { prefix :: Prefix
     , sequenceNumber :: Int
     , priorDigest :: Digest
     , anchors :: Array Json
     }
  -> Event
interaction c =
  Interaction versioned { digest = computeSaid (eventText (Interaction versioned)) }
  where
  blank =
    { version: versionPlaceholder
    , digest: saidPlaceholder
    , prefix: c.prefix
    , sequenceNumber: c.sequenceNumber
    , priorDigest: c.priorDigest
    , anchors: c.anchors
    }
  versioned = blank
    { version = mkVersion (byteLength (eventText (Interaction blank))) }

-- | Decode the wire form of a signed event,
-- | `{"event": <KERI event>, "signatures": [{"index": i, "signature": s}]}`,
-- | accepting only the labels keri-hs serializes for each kind, `s` in
-- | canonical hexadecimal, and so the thresholds.
decodeSignedEvent :: Exact -> Either String SignedEvent
decodeSignedEvent json = do
  o <- object "signed event" json
  exactKeys "signed event" [ "event", "signatures" ] o
  event <- field o "event" >>= decodeEvent
  sigs <- field o "signatures" >>= array "signatures" >>= traverse signature
  pure { event, signatures: sigs }
  where
  signature j = do
    o <- object "signature" j
    exactKeys "signature" [ "index", "signature" ] o
    index <- field o "index" >>= nonNegative
    sig <- field o "signature" >>= string "signature"
    pure { index, signature: sig }
  nonNegative j = do
    n <- note "index: not a natural number" (exactInteger j)
    note "index: too large" (Int.fromString (BigInt.toString n))

decodeEvent :: Exact -> Either String Event
decodeEvent json = do
  o <- object "KERI event" json
  t <- field o "t" >>= string "t"
  let
    str k = field o k >>= string k
    strs k = field o k >>= array k >>= traverse (string k)
    hex k = str k >>= \v -> note (k <> ": not canonical hexadecimal") (canonicalHex v)
    anchorsOf = field o "a" >>= array "a" <#> map (fromString <<< exactRaw)
  case t of
    "icp" -> do
      exactKeys "icp" [ "v", "t", "d", "i", "s", "kt", "k", "nt", "n", "bt", "b", "c", "a" ] o
      version <- str "v"
      digest <- str "d"
      prefix <- str "i"
      sequenceNumber <- hex "s"
      signingThreshold <- hex "kt"
      keys <- strs "k"
      nextThreshold <- hex "nt"
      nextKeys <- strs "n"
      witnessThreshold <- hex "bt"
      witnesses <- strs "b"
      config <- strs "c"
      anchors <- anchorsOf
      pure $ Inception
        { version, digest, prefix, sequenceNumber, signingThreshold, keys, nextThreshold, nextKeys, witnessThreshold, witnesses, config, anchors }
    "rot" -> do
      exactKeys "rot" [ "v", "t", "d", "i", "s", "p", "kt", "k", "nt", "n", "bt", "br", "ba", "a" ] o
      version <- str "v"
      digest <- str "d"
      prefix <- str "i"
      sequenceNumber <- hex "s"
      priorDigest <- str "p"
      signingThreshold <- hex "kt"
      keys <- strs "k"
      nextThreshold <- hex "nt"
      nextKeys <- strs "n"
      witnessThreshold <- hex "bt"
      witnessesRemoved <- strs "br"
      witnessesAdded <- strs "ba"
      anchors <- anchorsOf
      pure $ Rotation
        { version, digest, prefix, sequenceNumber, priorDigest, signingThreshold, keys, nextThreshold, nextKeys, witnessThreshold, witnessesRemoved, witnessesAdded, anchors }
    "ixn" -> do
      exactKeys "ixn" [ "v", "t", "d", "i", "s", "p", "a" ] o
      version <- str "v"
      digest <- str "d"
      prefix <- str "i"
      sequenceNumber <- hex "s"
      priorDigest <- str "p"
      anchors <- anchorsOf
      pure $ Interaction { version, digest, prefix, sequenceNumber, priorDigest, anchors }
    "rct" -> do
      exactKeys "rct" [ "v", "t", "d", "i", "s" ] o
      version <- str "v"
      digest <- str "d"
      prefix <- str "i"
      sequenceNumber <- hex "s"
      pure $ Receipt { version, digest, prefix, sequenceNumber }
    other -> Left ("unknown event type " <> show other)

-- | The wire form of a signed event: the event in its canonical form.
encodeSignedEvent :: SignedEvent -> String
encodeSignedEvent se =
  "{\"event\":" <> eventText se.event <> ",\"signatures\":"
    <> stringify (signaturesJson se.signatures)
    <> "}"

signaturesJson :: Array { index :: Int, signature :: String } -> Json
signaturesJson = fromArray <<< map \s ->
  fromObject $ Object.fromFoldable
    [ Tuple "index" (fromNumber (Int.toNumber s.index))
    , Tuple "signature" (fromString s.signature)
    ]

-- | The canonical bytes of a signed event: its serialization and its
-- | signatures, as a string that two equal events share.
wireBytes :: SignedEvent -> String
wireBytes se = eventText se.event <> stringify (signaturesJson se.signatures)

object :: String -> Exact -> Either String (Object Exact)
object what = note (what <> ": not an object") <<< exactObject

array :: String -> Exact -> Either String (Array Exact)
array what = note (what <> ": not an array") <<< exactArray

string :: String -> Exact -> Either String String
string what = note (what <> ": not a string") <<< exactString

field :: Object Exact -> String -> Either String Exact
field o k = note ("missing " <> k) (Object.lookup k o)

-- | The object has exactly these labels.
exactKeys :: String -> Array String -> Object Exact -> Either String Unit
exactKeys what labels o =
  unless (Array.sort (Object.keys o) == Array.sort labels)
    $ Left (what <> ": fields must be exactly " <> show labels)

canonicalHex :: String -> Maybe Int
canonicalHex t = do
  n <- Int.fromStringAs Int.hexadecimal t
  if n >= 0 && intToHex n == t then Just n else Nothing
