{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE TupleSections #-}

{- |
Module      : KelGroups.Checkpoint
Description : A group without the history before
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The history of a group only grows, and its last digest can be proved only with
all of it. A checkpoint is what the group has come to at one action, whole
(Lean @KelGroups.Sovereign.Checkpoint@): with it the group goes on without the
actions before, and whoever has it accepts and refuses what those who have
everything do.

Whoever has the history makes the same checkpoint of the same action, byte for
byte (Lean @one_checkpoint@), so the admins sign for one: each puts its print
in an action ('KelGroups.Group.Vouch'). It is enough when more of them have
signed than have not ('KelGroups.Group.vouching').

It is a JSON object, and its print is the Blake3 digest of that object written
with no spaces and with the keys of every object in order:

> { "checkpoint": "kelgroups 1", "group": <id>, "head": <digest>, "count": n
> , "state": <the group>, "madeFor": [[<member>, <key>], ..]
> , "people": [<identity>, ..], "key": <the key's last change>
> , "inside": <what the application has come to, locked> }

Whoever goes on from one needs of each identity only the events after the one it
names ('standings', 'withNews'). They may have made it themselves, to forget what
they have read, or have it from the server, which holds out the latest that is
right ('fits').

What is in it is only of groups whose content is locked. What the application
has come to is written and read by "KelGroups.Reading".
-}
module KelGroups.Checkpoint
    ( Checkpoint (..)
    , encodeCheckpoint
    , decodeCheckpoint
    , checkpointPrint
    , canonicalJson

      -- * Its parts
    , encodeGroup
    , parseGroup
    , encodePerson
    , parsePerson

      -- * Going on from one
    , standings
    , withNews

      -- * Holding one out
    , fits
    , Unfit (..)
    ) where

import Control.Monad (forM, unless, void, when)
import Data.Aeson (Value (..), object, withObject, (.:), (.=))
import Data.Aeson.Encoding
    ( Encoding
    , encodingToLazyByteString
    , list
    , pair
    , pairs
    , value
    )
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Parser, parseEither)
import Data.Bifunctor (first)
import Data.ByteString (ByteString)
import Data.ByteString.Lazy qualified as LB
import Data.Foldable (toList)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import KelGroups.Address (address, addressText)
import KelGroups.Group
    ( Action (prev)
    , Chain
    , Checkpoint (..)
    , Coming (..)
    , Group (..)
    , KeyCopy (..)
    , KeyThen (..)
    , Proposal (..)
    , Roster (..)
    , Vouching (..)
    , chainActions
    , chainCheckpoint
    , chainId
    , cutAt
    , encodeConfig
    , encodeMutation
    , parseConfig
    , parseMutation
    , vouching
    )
import KelGroups.Kel
    ( KelRefusal (..)
    , MemberKel
    , Standing (..)
    , canonical
    , fromStanding
    , kelPrefix
    , replayKel
    , replayOn
    )
import KelGroups.Kel.Codec (base64Of, exactKeys)
import KelGroups.Locked (copySize)
import KelGroups.ServerKey (ServerKey, serverKey, serverKeyText)
import Keri.Cesr.DerivationCode (DerivationCode (Blake2bDigest))
import Keri.Cesr.Encode qualified as Cesr
import Keri.Cesr.Primitive (Primitive (..))
import Keri.Crypto.Blake3 qualified as Blake3
import Keri.Kel (SignedEvent)

format :: Text
format = "kelgroups 1"

-- | What the admins sign for.
checkpointPrint :: Checkpoint -> Text
checkpointPrint c =
    Cesr.encode
        Primitive
            { code = Blake2bDigest
            , raw = Blake3.hash (canonicalJson (encodeCheckpoint c))
            }

-- | With no spaces, and with the keys of every object in order.
canonicalJson :: Value -> ByteString
canonicalJson = LB.toStrict . encodingToLazyByteString . go
  where
    go :: Value -> Encoding
    go = \case
        Object o -> pairs (foldMap (\(k, v) -> pair k (go v)) (KeyMap.toAscList o))
        Array xs -> list go (toList xs)
        other -> value other

{- | The histories of those in a checkpoint, as far as it has them: nothing but
where each goes on from.
-}
standings
    :: Checkpoint -> Either (Text, KelRefusal) (Map Text MemberKel)
standings c =
    Map.fromList
        <$> forM
            (pointPeople c)
            (\s -> let x = standingPrefix s in (x,) <$> first (x,) (fromStanding s))

{- | Histories with what was signed since. Whoever is not among them yet comes
whole.
-}
withNews
    :: Map Text MemberKel
    -> Map Text [SignedEvent]
    -> Either (Text, KelRefusal) (Map Text MemberKel)
withNews kels news = Map.union <$> Map.traverseWithKey grown news <*> pure kels
  where
    grown x events = first (x,) $ do
        kel <- case (Map.lookup x kels, events) of
            (Just kel, _) -> replayOn kel events
            (Nothing, e : es) -> replayKel e es
            (Nothing, []) -> Left Unhosted
        if kelPrefix kel == x then Right kel else Left Unhosted

-- | Why a server does not hold a checkpoint out to the members.
data Unfit
    = -- | It is not what this history comes to at that place
      NotOfThisHistory
    | -- | These admins have not signed for it, and are too many
      NotSignedBy [Text]
    deriving stock (Show, Eq)

{- | Whether a checkpoint is of this history and enough admins have signed for
it. What is locked in it only the members can tell, and the admins' signatures
are for that too. The signatures are counted by the state that it brings, so only
once that is known to be the one of this history: a made-up one could be of any
size.
-}
fits :: Map Text MemberKel -> Chain -> Checkpoint -> Either Unfit ()
fits kels chain c = do
    let after = drop (pointCount c - before) (chainActions chain)
        Vouching{notVouching, vouchedEnough} =
            vouching (pointState c) (pointHead c) (checkpointPrint c) after
    unless (pointGroup c == chainId chain && before <= pointCount c) $
        Left NotOfThisHistory
    unless (all ((== Just (pointHead c)) . prev) (take 1 after)) $
        Left NotOfThisHistory
    unless
        (cutAt kels chain (pointCount c) == Just c{pointInside = T.empty})
        $ Left NotOfThisHistory
    unless vouchedEnough $ Left (NotSignedBy notVouching)
  where
    before = maybe 0 pointCount (chainCheckpoint chain)

encodePerson :: Standing -> Value
encodePerson s =
    object
        [ "id" .= standingPrefix s
        , "introduction" .= standingIntroduction s
        , "tip" .= standingTip s
        , "sn" .= standingSn s
        , "keys" .= standingKeys s
        , "threshold" .= standingThreshold s
        , "nextKeys" .= standingNextKeys s
        , "nextThreshold" .= standingNextThreshold s
        , "quantum" .= standingQuantum s
        ]

encodeCheckpoint :: Checkpoint -> Value
encodeCheckpoint
    Checkpoint
        { pointGroup
        , pointHead
        , pointCount
        , pointState
        , pointMadeFor
        , pointPeople
        , pointKey
        , pointInside
        } =
        object
            [ "checkpoint" .= format
            , "group" .= pointGroup
            , "head" .= pointHead
            , "count" .= pointCount
            , "state" .= encodeGroup pointState
            , "madeFor" .= pointMadeFor
            , "people" .= map encodePerson pointPeople
            , "key" .= key pointKey
            , "inside" .= pointInside
            ]
      where
        key KeyThen{keyThenAt, keyThenPrev, keyThenPrint, keyThenCopies} =
            object
                [ "at" .= keyThenAt
                , "prev" .= keyThenPrev
                , "print" .= keyThenPrint
                , "copies"
                    .= [ object ["for" .= copyMember, "with" .= copyWith, "copy" .= copyLocked]
                       | KeyCopy{copyMember, copyWith, copyLocked} <- keyThenCopies
                       ]
                ]

-- | A group as of one action.
encodeGroup :: Group -> Value
encodeGroup g =
    object
        [ "members" .= members (groupRoster g)
        , "admins" .= admins (groupRoster g)
        , "seen" .= Map.toAscList (seen g)
        , "here" .= Set.toAscList (here g)
        , "settings" .= encodeConfig (config g)
        , "proposals" .= map proposal (proposals g)
        , "time" .= lastTime g
        , "server" .= serverKeyText (acceptedKey g)
        , "place" .= fmap addressText (place g)
        , "coming" .= map comes (coming g)
        ]
  where
    proposal Proposal{proposalId, proposer, mutation, approvals, due} =
        object
            [ "id" .= proposalId
            , "proposer" .= proposer
            , "mutation" .= encodeMutation mutation
            , "approvals" .= approvals
            , "due" .= due
            ]
    comes Coming{comer, comeTo, comeKey} =
        object
            [ "admin" .= comer
            , "to" .= addressText comeTo
            , "key" .= serverKeyText comeKey
            ]

{- | Refused when it is not written as 'encodeCheckpoint' does, or says what no
group comes to. That it is the checkpoint of a history is only for its signers
to say.
-}
decodeCheckpoint :: Value -> Either String Checkpoint
decodeCheckpoint = parseEither parseCheckpoint

parseCheckpoint :: Value -> Parser Checkpoint
parseCheckpoint = withObject "checkpoint" $ \o -> do
    exactKeys
        "checkpoint"
        [ "checkpoint"
        , "group"
        , "head"
        , "count"
        , "state"
        , "madeFor"
        , "people"
        , "key"
        , "inside"
        ]
        o
    f <- o .: "checkpoint"
    unless (f == format) $ fail ("checkpoint: not " <> show format)
    pointGroup <- o .: "group" >>= digest
    pointHead <- o .: "head" >>= digest
    pointCount <- o .: "count"
    pointState <- o .: "state" >>= parseGroup
    pointMadeFor <- o .: "madeFor"
    pointPeople <- o .: "people" >>= traverse (parsePerson pointGroup)
    pointKey <- o .: "key" >>= parseKeyThen
    pointInside <- o .: "inside" >>= base64Of (> 24)
    when (pointCount < 1) $ fail "count: no action"
    let people = map standingPrefix pointPeople
        there = Set.fromList people
        Roster{members, admins} = groupRoster pointState
        inIt = Set.fromList members
    unless (ordered people) $
        fail "people: not in the order of the identifiers, each once"
    unless (ordered (map fst pointMadeFor)) $
        fail "madeFor: not in the order of the identifiers, each once"
    unless
        ( all (`Set.member` there) (members <> map fst pointMadeFor)
            && all (`Set.member` inIt) admins
            && Set.size inIt == length members
            && Set.size (Set.fromList admins) == length admins
        )
        $ fail "state: a member who is not among the people, or twice"
    pure
        Checkpoint
            { pointGroup
            , pointHead
            , pointCount
            , pointState
            , pointMadeFor
            , pointPeople
            , pointKey
            , pointInside
            }
  where
    ordered xs = and (zipWith (<) xs (drop 1 xs))

parseGroup :: Value -> Parser Group
parseGroup = withObject "state" $ \o -> do
    exactKeys
        "state"
        [ "members"
        , "admins"
        , "seen"
        , "here"
        , "settings"
        , "proposals"
        , "time"
        , "server"
        , "place"
        , "coming"
        ]
        o
    members <- o .: "members"
    admins <- o .: "admins"
    seen <- o .: "seen"
    here <- o .: "here"
    config <- o .: "settings" >>= parseConfig
    proposals <- o .: "proposals" >>= traverse parseProposal
    lastTime <- o .: "time"
    acceptedKey <- o .: "server" >>= server
    place <- o .: "place" >>= traverse at
    coming <- o .: "coming" >>= traverse comes
    let kept = Map.fromList seen
        present = Set.fromList here
    unless (Map.toAscList kept == seen && Set.toAscList present == here) $
        fail "state: not in the order of the identifiers, each once"
    pure
        Group
            { groupRoster = Roster{members, admins}
            , seen = kept
            , here = present
            , config
            , proposals
            , lastTime
            , acceptedKey
            , place
            , coming
            }
  where
    at t = either (fail . T.unpack . ("place: " <>)) pure (address t)
    comes = withObject "coming" $ \o -> do
        exactKeys "coming" ["admin", "to", "key"] o
        Coming
            <$> o .: "admin"
            <*> (o .: "to" >>= at)
            <*> (o .: "key" >>= server)

server :: Text -> Parser ServerKey
server = either (fail . T.unpack) pure . serverKey

parseProposal :: Value -> Parser Proposal
parseProposal = withObject "proposal" $ \o -> do
    exactKeys
        "proposal"
        ["id", "proposer", "mutation", "approvals", "due"]
        o
    proposalId <- o .: "id" >>= digest
    proposer <- o .: "proposer"
    mutation <- o .: "mutation" >>= parseMutation
    approvals <- o .: "approvals"
    due <- o .: "due"
    pure Proposal{proposalId, proposer, mutation, approvals, due}

parsePerson :: Text -> Value -> Parser Standing
parsePerson home = withObject "identity" $ \o -> do
    exactKeys
        "identity"
        [ "id"
        , "introduction"
        , "tip"
        , "sn"
        , "keys"
        , "threshold"
        , "nextKeys"
        , "nextThreshold"
        , "quantum"
        ]
        o
    standingPrefix <- o .: "id" >>= digest
    standingIntroduction <- o .: "introduction" >>= traverse digest
    standingTip <- o .: "tip" >>= digest
    standingSn <- o .: "sn"
    standingKeys <- o .: "keys"
    standingThreshold <- o .: "threshold"
    standingNextKeys <- o .: "nextKeys"
    standingNextThreshold <- o .: "nextThreshold"
    standingQuantum <- o .: "quantum" >>= base64Of (== 1184)
    pure
        Standing
            { standingPrefix
            , standingHome = home
            , standingIntroduction
            , standingTip
            , standingSn
            , standingKeys
            , standingThreshold
            , standingNextKeys
            , standingNextThreshold
            , standingQuantum
            }

parseKeyThen :: Value -> Parser KeyThen
parseKeyThen = withObject "key" $ \o -> do
    exactKeys "key" ["at", "prev", "print", "copies"] o
    keyThenAt <- o .: "at" >>= digest
    keyThenPrev <- o .: "prev"
    unless (T.null keyThenPrev) $ void (digest keyThenPrev)
    keyThenPrint <- o .: "print" >>= base64Of (== 32)
    keyThenCopies <- o .: "copies" >>= traverse copy
    pure KeyThen{keyThenAt, keyThenPrev, keyThenPrint, keyThenCopies}
  where
    copy = withObject "copy" $ \o -> do
        exactKeys "copy" ["for", "with", "copy"] o
        KeyCopy
            <$> o .: "for"
            <*> o .: "with"
            <*> (o .: "copy" >>= base64Of (== copySize))

digest :: Text -> Parser Text
digest d
    | isJust (canonical Blake2bDigest d) = pure d
    | otherwise = fail (show d <> ": not a digest")
