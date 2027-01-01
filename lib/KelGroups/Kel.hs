{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : KelGroups.Kel
Description : Member KELs and the KERI rule on append
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A member KEL is the key event log of one member identifier,
hosted by the server. This module is pure: it holds the KEL
type and the KERI rule every appended event must satisfy
(the Lean model's abstract @icpOk@ and @rotOk@).

* The event's @d@ is its SAID; an inception's @i@ is its @d@
  and its @s@ is 0.
* Rotations and interactions extend the tip: @i@ is the KEL
  prefix, @p@ the tip digest, @s@ the tip's @s@ + 1.
* Pre-rotation is mandatory: inception and rotation commit to
  next keys (@n@ non-empty, 1 <= @nt@ <= |@n@|), with
  1 <= @kt@ <= |@k@|, and a rotation's @k@ reveals exactly the
  previous establishment event's commitment.
* Signatures are indexed into the controlling keys and verified
  over the keri-hs canonical serialization: an inception and a
  rotation by their own @k@ (a rotation also meets the prior
  @nt@ over the same revealed keys), an interaction by the
  current keys.
* No witnesses.
* An identity takes part in one group, and its inception says which:
  its @a@ is exactly one of

  > {"t": "found", "quantum": <key>}
  > {"t": "join", "group": <id>, "quantum": <key>}

  A founded group has the founder's identifier. Either may also hold
  @"introduction"@, the digest of what the person showed to be
  recognised; no rule looks at it.
* The inception and every rotation write the member's ML-KEM-768 public
  key, 1184 bytes in base64url, by which the group's key is locked for
  them beside their signing key. A rotation's @a@ is exactly

  > {"quantum": <key>}

Built on keri-hs event types, serialization, SAID and
pre-rotation primitives; @Keri.Kel.Append@ is not used, as it
checks a rotation against the prior keys and does not require a
next-key commitment.
-}
module KelGroups.Kel
    ( MemberKel
    , Standing (..)
    , standing
    , standingAmong
    , standsFrom
    , fromStanding
    , KelRefusal (..)
    , kelPrefix
    , kelHome
    , kelIntroduction
    , kelEvents
    , quantumFor
    , host
    , rotate
    , appendInteraction
    , replayKel
    , replayOn
    , tip
    , lastSn
    , currentKeys
    , everyKey
    , signedByCurrentKey
    , signaturesMeet
    , canonical
    , ownedKey
    , ofNewerKind
    , serverKeysIn
    , newerKindReason
    ) where

import Control.Monad (foldM, guard, unless, when)
import Crypto.ECC.Edwards25519 qualified as Edwards
import Crypto.Error (maybeCryptoError)
import Data.Aeson (Value (..), encode, withObject, (.:), (.:?))
import Data.Aeson.Key qualified as Key
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Parser, parseMaybe)
import Data.ByteArray.Encoding
    ( Base (Base64URLUnpadded)
    , convertFromBase
    )
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy.Char8 qualified as LC
import Data.Char (isAsciiLower, isAsciiUpper, isDigit)
import Data.Either (isLeft)
import Data.Foldable (foldl', toList)
import Data.List (nub)
import Data.Maybe (fromMaybe, isJust, listToMaybe)
import Data.Sequence (Seq, (|>))
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import KelGroups.Address (Address)
import KelGroups.Kel.Codec (base64Of)
import KelGroups.Locked (isQuantumKey)
import Keri.Cesr.Decode qualified as Cesr
import Keri.Cesr.DerivationCode (DerivationCode (..), identifyCode)
import Keri.Cesr.Encode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (..))
import Keri.Crypto.Blake3 qualified as Blake3
import Keri.Crypto.Ed25519 qualified as Ed25519
import Keri.Crypto.SAID (verifySaid)
import Keri.Event
    ( Event (..)
    , EventType
    , InceptionData (..)
    , InteractionData (..)
    , RotationData (..)
    , eventType
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Event.Version (mkVersion)
import Keri.Kel (SignedEvent (..))
import Keri.KeyState.PreRotation (verifyCommitment)

{- | A hosted member KEL: non-empty, oldest event first, every
event accepted by the rule against the events before it.
Built only by 'host' and extended only by 'rotate' and
'appendInteraction'.
-}
data MemberKel = MemberKel
    { kelPrefix :: Text
    -- ^ The identifier: the SAID of the inception
    , kelHome :: Text
    -- ^ Lean @home@: the only group the identity can take part in
    , kelIntroduction :: Maybe Text
    -- ^ The digest of the introduction, if there was one
    , kelFrom :: Maybe Standing
    -- ^ What a checkpoint says of it, when the events before are not here
    , kelLog :: Seq SignedEvent
    , kelTip :: Text
    , kelSn :: Int
    , kelKeys :: [Text]
    , kelThreshold :: Int
    , kelNextKeys :: [Text]
    , kelNextThreshold :: Int
    }
    deriving stock (Show, Eq)

{- | Lean @Person@: what a checkpoint keeps of the history of one identity.
With it the events after go on as with the whole history.
-}
data Standing = Standing
    { standingPrefix :: Text
    , standingHome :: Text
    , standingIntroduction :: Maybe Text
    , standingTip :: Text
    , standingSn :: Int
    , standingKeys :: [Text]
    , standingThreshold :: Int
    , standingNextKeys :: [Text]
    , standingNextThreshold :: Int
    , standingQuantum :: Text
    -- ^ The ML-KEM key written with the keys above
    }
    deriving stock (Show, Eq)

{- | Lean @Cut@: an identity as of its last action, or of its first event when
it never acted. Changes of key after that have no place among the actions of
the others, so they are told after the checkpoint. Nothing when the history
does not hold the ML-KEM key, which no history accepted here lacks.
-}
standing :: MemberKel -> Maybe Standing
standing = standingBy (const True)

{- | The same, as of the last of these actions, by their digests: where the
identity stood when the last of them was taken.
-}
standingAmong :: Set Text -> MemberKel -> Maybe Standing
standingAmong = standingBy . flip Set.member

standingBy :: (Text -> Bool) -> MemberKel -> Maybe Standing
standingBy among kel = do
    begun <- case kelFrom kel of
        Just s -> pure s
        Nothing ->
            pure
                Standing
                    { standingPrefix = kelPrefix kel
                    , standingHome = kelHome kel
                    , standingIntroduction = kelIntroduction kel
                    , standingTip = kelPrefix kel
                    , standingSn = 0
                    , standingKeys = []
                    , standingThreshold = 0
                    , standingNextKeys = []
                    , standingNextThreshold = 0
                    , standingQuantum = T.empty
                    }
    let upTo = Seq.dropWhileR (later . event) (kelLog kel)
        end = foldl' after begun (event <$> upTo)
    end <$ guard (not (T.null (standingQuantum end)))
  where
    later = \case
        Rotation{} -> True
        Interaction InteractionData{digest} -> not (among digest)
        _ -> False
    after s = \case
        Inception InceptionData{..} ->
            s
                { standingTip = digest
                , standingKeys = keys
                , standingThreshold = signingThreshold
                , standingNextKeys = nextKeys
                , standingNextThreshold = nextThreshold
                , standingQuantum = fromMaybe T.empty (quantumIn anchors)
                }
        Rotation RotationData{..} ->
            s
                { standingTip = digest
                , standingSn = sequenceNumber
                , standingKeys = keys
                , standingThreshold = signingThreshold
                , standingNextKeys = nextKeys
                , standingNextThreshold = nextThreshold
                , standingQuantum = fromMaybe T.empty (quantumIn anchors)
                }
        Interaction InteractionData{..} ->
            s{standingTip = digest, standingSn = sequenceNumber}
        Receipt{} -> s

-- | What a checkpoint said of it, when it goes on from one.
standsFrom :: MemberKel -> Maybe Standing
standsFrom = kelFrom

{- | An identity as a checkpoint has it, with no event after. Refused when what
is written could not have come of a history.
-}
fromStanding :: Standing -> Either KelRefusal MemberKel
fromStanding s@Standing{..} = do
    establishment
        standingKeys
        standingThreshold
        standingNextKeys
        standingNextThreshold
        True
    knownKinds (standingKeys <> standingNextKeys)
    unless (all isDigest [standingPrefix, standingHome, standingTip]) $
        Left SaidMismatch
    unless (all isDigest standingIntroduction) $ Left NoGroupNamed
    unless (standingSn >= 0) $ Left NotTipSuccessor
    unless (isJust (writtenKey (String standingQuantum))) $
        Left NoQuantumKey
    pure
        MemberKel
            { kelPrefix = standingPrefix
            , kelHome = standingHome
            , kelIntroduction = standingIntroduction
            , kelFrom = Just s
            , kelLog = Seq.empty
            , kelTip = standingTip
            , kelSn = standingSn
            , kelKeys = standingKeys
            , kelThreshold = standingThreshold
            , kelNextKeys = standingNextKeys
            , kelNextThreshold = standingNextThreshold
            }
  where
    isDigest = isJust . canonical Blake2bDigest

-- | Why an event is refused. A refused event changes nothing.
data KelRefusal
    = -- | Not the event kind this append accepts
      UnexpectedEventKind EventType
    | -- | @d@ is not the SAID of the event
      SaidMismatch
    | -- | An inception whose @i@ is not its @d@
      PrefixNotSaid
    | -- | An inception whose @s@ is not 0
      InceptionNotFirst
    | {- | An inception that does not say, and only say, which group its
      identity is for
      -}
      NoGroupNamed
    | {- | An inception or a rotation that does not write the ML-KEM public
      key of its member, or writes one of another length
      -}
      NoQuantumKey
    | -- | No next-key commitment: @n@ empty or @nt@ 0
      MissingNextCommitment
    | -- | @kt@ or @nt@ outside 1 .. number of keys
      ThresholdOutOfRange
    | -- | Witnesses or a witness threshold
      WitnessesPresent
    | {- | Otherwise right, but not as KERI programs write or take it: a
      declared size that is not its own, configuration traits, a number
      that is not whole, or a backspace or form feed in a text
      -}
      NotAsKeriWrites
    | -- | @i@ is not the prefix of the KEL it extends
      ForeignPrefix
    | -- | @p@ is not the tip digest or @s@ not the tip's @s@ + 1
      NotTipSuccessor
    | -- | A rotation's @k@ is not the committed next keys
      CommitmentNotRevealed
    | -- | Signatures invalid or under the threshold
      InvalidSignatures
    | {- | A key, a promised key or a signature of a kind this program does
      not know: a newer program made it
      -}
      NewerKind
    | -- | An inception of a hosted prefix
      AlreadyHosted
    | -- | A rotation or an action of a prefix that is not hosted
      Unhosted
    | -- | A rotation of an identity whose group was moved to this address
      GroupMovedAway Address
    | {- | An inception or a rotation of an identity that is in no group,
      when the server keeps as much of such identities as it wants to
      -}
      TooManyWaiting
    | -- | Server: one removed from the group has added all they may
      TooManyAfterRemoval
    deriving stock (Show, Eq)

-- | What is said of a history that holds something of a newer kind.
newerKindReason :: Text
newerKindReason =
    "holds a kind of key this program does not know, so it cannot say \
    \whether it is right; a newer version may"

{- | The signed events of the KEL, oldest first: all of them, or those after a
checkpoint.
-}
kelEvents :: MemberKel -> [SignedEvent]
kelEvents = toList . kelLog

-- | Lean @tip@: the digest of the last event.
tip :: MemberKel -> Text
tip = kelTip

-- | The number of the last event, the first being 0.
lastSn :: MemberKel -> Int
lastSn = kelSn

{- | The ML-KEM public key that was written with this signing key: by the
first inception or rotation that has it as its first key. What is written
goes with the first key of its event alone.
-}
quantumFor :: MemberKel -> Text -> Maybe Text
quantumFor kel key =
    listToMaybe $
        [ standingQuantum
        | Just Standing{standingKeys, standingQuantum} <- [kelFrom kel]
        , take 1 standingKeys == [key]
        ]
            <> [ q
               | SignedEvent{event} <- kelEvents kel
               , Just (keys, anchors) <- [establishing event]
               , take 1 keys == [key]
               , Just q <- [quantumIn anchors]
               ]
  where
    establishing = \case
        Inception InceptionData{keys, anchors} -> Just (keys, anchors)
        Rotation RotationData{keys, anchors} -> Just (keys, anchors)
        _ -> Nothing

{- | The ML-KEM public key in the one anchor of an inception or a rotation:
1184 bytes that are one, by the check of FIPS 203.
-}
quantumIn :: [Value] -> Maybe Text
quantumIn = \case
    [Object o] -> KeyMap.lookup "quantum" o >>= writtenKey
    _ -> Nothing

-- | An ML-KEM public key as it is written.
writtenKey :: Value -> Maybe Text
writtenKey value = do
    written <- parseMaybe (base64Of (== 1184)) value
    bytes <-
        either (const Nothing) Just $
            convertFromBase Base64URLUnpadded (TE.encodeUtf8 written)
    guard (isQuantumKey bytes)
    pure written

-- | The controlling keys and signing threshold.
currentKeys :: MemberKel -> ([Text], Int)
currentKeys kel = (kelKeys kel, kelThreshold kel)

{- | Every controlling key the identity has had, or has had since the
checkpoint it goes on from.
-}
everyKey :: MemberKel -> [Text]
everyKey kel =
    maybe [] standingKeys (kelFrom kel)
        <> concatMap (revealed . event) (kelEvents kel)
  where
    revealed = \case
        Inception InceptionData{keys} -> keys
        Rotation RotationData{keys} -> keys
        _ -> []

{- | Whether one of the current controlling keys signed these bytes,
whatever threshold the identity needs for its events.
-}
signedByCurrentKey :: MemberKel -> ByteString -> Text -> Bool
signedByCurrentKey kel msg sig =
    any
        (\i -> signaturesMeet (kelKeys kel) 1 msg [(i, sig)])
        [0 .. length (kelKeys kel) - 1]

-- | Lean @host@: a new KEL from a valid inception.
host :: SignedEvent -> Either KelRefusal MemberKel
host se@SignedEvent{event, signatures} = case event of
    Inception InceptionData{..} -> do
        unless (verifySaid event) $ Left SaidMismatch
        unless (prefix == digest) $ Left PrefixNotSaid
        unless (sequenceNumber == 0) $ Left InceptionNotFirst
        establishment
            keys
            signingThreshold
            nextKeys
            nextThreshold
            (witnessThreshold == 0 && null witnesses)
        unless
            ( signaturesHold
                keys
                signingThreshold
                (serializeEvent event)
                signatures
            )
            $ Left InvalidSignatures
        {- the kind comes right after the signatures: what a newer program
        writes beside a new key it may write in a new way -}
        knownKinds $ keys <> nextKeys
        (named, introduction) <-
            maybe (Left NoGroupNamed) Right $ purpose anchors
        asKeriWrites event
        unless (isJust (quantumIn anchors)) $ Left NoQuantumKey
        pure
            MemberKel
                { kelPrefix = prefix
                , kelHome = fromMaybe prefix named
                , kelIntroduction = introduction
                , kelFrom = Nothing
                , kelLog = Seq.singleton se
                , kelTip = digest
                , kelSn = 0
                , kelKeys = keys
                , kelThreshold = signingThreshold
                , kelNextKeys = nextKeys
                , kelNextThreshold = nextThreshold
                }
    other -> Left (UnexpectedEventKind (eventType other))

-- | Whether a rotation's anchors are its ML-KEM key and nothing else.
writesKeyOnly :: [Value] -> Bool
writesKeyOnly anchors = case anchors of
    [Object o] -> KeyMap.size o == 1 && isJust (quantumIn anchors)
    _ -> False

{- | The group an inception names, none for a founder's, and the digest
of the introduction.
-}
purpose :: [Value] -> Maybe (Maybe Text, Maybe Text)
purpose = \case
    [anchor] -> parseMaybe parsePurpose anchor
    _ -> Nothing

parsePurpose :: Value -> Parser (Maybe Text, Maybe Text)
parsePurpose = withObject "purpose" $ \o -> do
    t <- o .: "t"
    named <- case t :: Text of
        "found" -> pure Nothing
        "join" -> Just <$> (o .: "group" >>= digestText)
        _ -> fail "neither found nor join"
    introduction <- o .:? "introduction" >>= traverse digestText
    -- What is in it is judged apart, so that it has its own refusal
    let quantum = fromEnum (KeyMap.member "quantum" o)
        labels = 1 + length named + length introduction + quantum
    unless (KeyMap.size o == labels) $ fail "other keys"
    pure (named, introduction)
  where
    digestText d
        | isJust (canonical Blake2bDigest d) = pure d
        | otherwise = fail "not a digest"

-- | Lean @rotate@: append a valid rotation extending the tip.
rotate :: MemberKel -> SignedEvent -> Either KelRefusal MemberKel
rotate kel se@SignedEvent{event, signatures} = case event of
    Rotation RotationData{..} -> do
        unless (verifySaid event) $ Left SaidMismatch
        extendsTip kel prefix priorDigest sequenceNumber
        establishment
            keys
            signingThreshold
            nextKeys
            nextThreshold
            ( witnessThreshold == 0
                && null witnessesAdded
                && null witnessesRemoved
            )
        unless (reveals (kelNextKeys kel) keys) $
            Left CommitmentNotRevealed
        let msg = serializeEvent event
        unless
            ( signaturesHold keys signingThreshold msg signatures
                && signaturesHold keys (kelNextThreshold kel) msg signatures
            )
            $ Left InvalidSignatures
        knownKinds $ keys <> nextKeys
        asKeriWrites event
        unless (writesKeyOnly anchors) $ Left NoQuantumKey
        pure
            kel
                { kelLog = kelLog kel |> se
                , kelTip = digest
                , kelSn = sequenceNumber
                , kelKeys = keys
                , kelThreshold = signingThreshold
                , kelNextKeys = nextKeys
                , kelNextThreshold = nextThreshold
                }
    other -> Left (UnexpectedEventKind (eventType other))

-- | Append a valid interaction, signed by the current keys.
appendInteraction
    :: MemberKel -> SignedEvent -> Either KelRefusal MemberKel
appendInteraction kel se@SignedEvent{event, signatures} =
    case event of
        Interaction InteractionData{..} -> do
            unless (verifySaid event) $ Left SaidMismatch
            extendsTip kel prefix priorDigest sequenceNumber
            unless
                ( signaturesMeet
                    (kelKeys kel)
                    (kelThreshold kel)
                    (serializeEvent event)
                    signatures
                )
                $ Left InvalidSignatures
            knownKinds $ concatMap serverKeysIn anchors
            asKeriWrites event
            pure
                kel
                    { kelLog = kelLog kel |> se
                    , kelTip = digest
                    , kelSn = sequenceNumber
                    }
        other -> Left (UnexpectedEventKind (eventType other))

{- | Rebuild a KEL from its inception and the events after it,
applying the rule to each.
-}
replayKel
    :: SignedEvent -> [SignedEvent] -> Either KelRefusal MemberKel
replayKel first rest = host first >>= (`replayOn` rest)

-- | The same, going on from what is there of it.
replayOn :: MemberKel -> [SignedEvent] -> Either KelRefusal MemberKel
replayOn = foldM extend
  where
    extend kel se = case event se of
        Rotation{} -> rotate kel se
        Interaction{} -> appendInteraction kel se
        other -> Left (UnexpectedEventKind (eventType other))

-- --------------------------------------------------------
-- Rule clauses
-- --------------------------------------------------------

{- | Whether the text is written as CESR writes a key, a digest or a
signature, with a code this program does not know: a newer program made
it. What is written otherwise, or with a known code and badly, is not of a
newer kind but wrong.
-}
ofNewerKind :: Text -> Bool
ofNewerKind t =
    not (T.null t)
        && T.length t `mod` 4 == 0
        && T.all base64url t
        && isLeft (identifyCode t)
  where
    base64url c =
        isAsciiUpper c
            || isAsciiLower c
            || isDigit c
            || c == '-'
            || c == '_'

{- | The keys of a server that a group anchor names: of the founding, of a
proposed move and of a proposed new key.
-}
serverKeysIn :: Value -> [Text]
serverKeysIn anchor =
    [ k
    | payload <- under "payload" anchor
    , at <- payload : under "mutation" payload
    , name <- ["server", "key"]
    , String k <- under name at
    ]
  where
    under name = \case
        Object o -> toList (KeyMap.lookup name o)
        _ -> []

{- | 'signaturesMeet' for an event that brings its keys: a signature at the
place of a key of a newer kind cannot be checked, and counts. With a key
this program knows, any signature that does not verify is a wrong one.
Never enough to accept an event: a key of a newer kind refuses it after.
-}
signaturesHold
    :: [Text] -> Int -> ByteString -> [(Int, Text)] -> Bool
signaturesHold keys threshold msg sigs =
    length sigs >= threshold
        && length (nub (map fst sigs)) == length sigs
        && all holds sigs
  where
    holds (i, sig) = case drop i keys of
        k : _ | i >= 0 -> ofNewerKind k || signaturesMeet [k] 1 msg [(0, sig)]
        _ -> False

-- | Every key is of a kind this program knows.
knownKinds :: [Text] -> Either KelRefusal ()
knownKinds texts = when (any ofNewerKind texts) $ Left NewerKind

-- | @i@, @p@ and @s@ extend the KEL tip.
extendsTip :: MemberKel -> Text -> Text -> Int -> Either KelRefusal ()
extendsTip kel prefix prior sn = do
    unless (prefix == kelPrefix kel) $ Left ForeignPrefix
    unless (prior == kelTip kel && sn == kelSn kel + 1) $
        Left NotTipSuccessor

-- | Thresholds, mandatory next-key commitment, no witnesses.
establishment
    :: [Text] -> Int -> [Text] -> Int -> Bool -> Either KelRefusal ()
establishment keys kt next nt noWitnesses = do
    when (null next || nt < 1) $ Left MissingNextCommitment
    unless (kt >= 1 && kt <= length keys && nt <= length next) $
        Left ThresholdOutOfRange
    unless noWitnesses $ Left WitnessesPresent

{- | KERI programs write an event again from what they read in it, and refuse
it when the bytes differ. So its size is the one it declares, and its anchors
hold nothing that they write in another way.
-}
asKeriWrites :: Event -> Either KelRefusal ()
asKeriWrites event =
    unless (sized && plain) $ Left NotAsKeriWrites
  where
    sized = said == mkVersion (BS.length (serializeEvent event))
    (said, plain) = case event of
        Inception InceptionData{version, config, anchors} ->
            (version, null config && all plainValue anchors)
        Rotation RotationData{version, anchors} ->
            (version, all plainValue anchors)
        Interaction InteractionData{version, anchors} ->
            (version, all plainValue anchors)
        Receipt{} -> (T.empty, False)

{- | Whole numbers, no longer than Python reads (4300 digits), and texts
without a backspace or a form feed.
-}
plainValue :: Value -> Bool
plainValue = \case
    Object o ->
        all
            (\(k, v) -> plainText (Key.toText k) && plainValue v)
            (KeyMap.toList o)
    Array xs -> all plainValue xs
    String t -> plainText t
    n@Number{} ->
        let digits = LC.dropWhile (== '-') (encode n)
        in  LC.all isDigit digits && LC.length digits <= 4300
    Bool _ -> True
    Null -> True
  where
    plainText = T.all (`notElem` ("\b\f" :: String))

-- | The revealed keys are exactly the committed ones, in order.
reveals :: [Text] -> [Text] -> Bool
reveals commitments revealed =
    length commitments == length revealed
        && and (zipWith committed revealed commitments)
  where
    committed k c
        -- The promise is the digest of the key's text, so it can be checked
        -- for a key of a newer kind too
        | ofNewerKind k = promise k == c
        | otherwise = verifyCommitment k c == Right True
    promise k =
        Cesr.encode
            Primitive
                { code = Blake2bDigest
                , raw = Blake3.hash (TE.encodeUtf8 k)
                }

{- | Every signature is a canonical Ed25519 signature at a
distinct index of an Ed25519 key that only its owner signs for and
verifies over the message, and there are at least @threshold@ of them.
-}
signaturesMeet
    :: [Text] -> Int -> ByteString -> [(Int, Text)] -> Bool
signaturesMeet keys threshold msg sigs =
    length sigs >= threshold
        && length (nub (map fst sigs)) == length sigs
        && all valid sigs
  where
    valid (i, sig)
        | i < 0 || i >= length keys = False
        | otherwise = case (ownedKey (keys !! i), theOneSignature sig) of
            (Just k, Just s) -> case Ed25519.publicKeyFromBytes k of
                Right pk -> Ed25519.verify pk msg s
                Left _ -> False
            _ -> False

{- | The raw bytes of an Ed25519 key, when nobody signs for it without its
secret. For the eight points of small order anybody can: such a key binds
nobody to what it signed. A point written in another way than its own is
refused too.
-}
ownedKey :: Text -> Maybe ByteString
ownedKey t = do
    raw <- canonical Ed25519PubKey t
    point <- maybeCryptoError (Edwards.pointDecode raw)
    let own = Edwards.pointEncode point == raw
        small = Edwards.pointEncode (Edwards.pointMulByCofactor point) == neutral
    raw <$ guard (own && not small)
  where
    neutral = BS.cons 1 (BS.replicate 31 0)

{- | The raw bytes of an Ed25519 signature. Its second half is a number below
the order of the group: with the order added it would verify as well, and
anybody could make a second signature from the first.
-}
theOneSignature :: Text -> Maybe ByteString
theOneSignature t = do
    raw <- canonical Ed25519Sig t
    raw
        <$ guard
            (BS.foldr' (\b n -> n * 256 + toInteger b) 0 (BS.drop 32 raw) < order)
  where
    order = 2 ^ (252 :: Int) + 27742317777372353535851937790883648493

-- | The raw bytes of a primitive of this code, in canonical CESR.
canonical :: DerivationCode -> Text -> Maybe ByteString
canonical c t = case Cesr.decode t of
    Right p@Primitive{code, raw}
        | code == c && Cesr.encode p == t -> Just raw
    _ -> Nothing
