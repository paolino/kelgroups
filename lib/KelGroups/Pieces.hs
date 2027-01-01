{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Pieces
Description : A history given some actions at a time
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A history only grows, and whoever reads a group for the first time needs all of
it. They need not hold it all at once: they read the first actions, keep what
the group had come to there ('KelGroups.Reading.checkpointOf'), let these go and
read on from it. What they come to is the same (Lean @goes_on_the_same@ and
@keys_go_on@).

Whoever came in later has no copy of the keys there were before. They find them
from the first copy that is theirs, back from key to key, and these changes come
at the end. So the changes are told apart from the actions, and beforehand: with
the keys found in them the first actions are read as those who were there read
them (Lean @a_piece_is_read_the_same@). Nothing here is taken on the word of who
tells it: a key counts only where an action brings that very one.
-}
module KelGroups.Pieces
    ( Piece (..)
    , pieceOf
    , KeyTold (..)
    , toldBy
    , keysTold
    , encodeKeyTold
    , decodeKeyTold
    ) where

import Data.Aeson (Value, object, withObject, (.:), (.=))
import Data.Aeson.Types (Parser)
import Data.Foldable (toList)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import KelGroups.Group
    ( Action (..)
    , Chain
    , Checkpoint (..)
    , KeyBack (..)
    , KeyChange (..)
    , KeyCopy (..)
    , KeyThen (..)
    , Locking (..)
    , actionDigest
    , chainActions
    , chainCheckpoint
    , peopleOf
    )
import KelGroups.Kel (MemberKel, Standing (..), kelEvents)
import Keri.Event (eventDigest, eventSequenceNumber)
import Keri.Kel (SignedEvent (..))

-- | Some actions of a history, after those somebody has.
data Piece = Piece
    { pieceEnd :: Text
    -- ^ The last of them, by its digest
    , pieceEvents :: Map Text [SignedEvent]
    {- ^ Of each one in the group by then, what comes after what they have, and
    before the first action that is in no piece yet. A change of key made
    meanwhile is there: nobody can say from the actions when it was
    -}
    }
    deriving stock (Eq, Show)

{- | The next actions, this many, for who has of each history the events up to
this number; nothing when no more than that are left.
-}
pieceOf
    :: Map Text MemberKel -> Chain -> Map Text Integer -> Int -> Maybe Piece
pieceOf kels chain have most = case splitAt most (dropWhile hasIt actions) of
    (now@(_ : _), later@(_ : _)) ->
        let ahead = Set.fromList (map actionDigest later)
            before = Set.notMember `flip` ahead
            people =
                foldMap
                    (Set.fromList . map standingPrefix . pointPeople)
                    (chainCheckpoint chain)
                    <> peopleOf (takeWhile (before . actionDigest) actions)
        in  Just
                Piece
                    { pieceEnd = actionDigest (last now)
                    , pieceEvents =
                        Map.filter (not . null) $
                            Map.mapWithKey
                                (\who -> takeWhile (before . digest) . after who . kelEvents)
                                (Map.restrictKeys kels people)
                    }
    _ -> Nothing
  where
    actions = chainActions chain
    digest = eventDigest . event
    number = toInteger . eventSequenceNumber . event
    after who = maybe id (\n -> dropWhile ((<= n) . number)) (Map.lookup who have)
    hasIt Action{signer, signed} =
        maybe False (number signed <=) (Map.lookup signer have)

{- | What is told of a change of key to one of those who are in the group now:
only their own copy is of use to them.
-}
data KeyTold = KeyTold
    { toldAt :: Text
    -- ^ The digest of the action that brought it
    , toldPrev :: Text
    -- ^ The head that action went on from, empty at the founding
    , toldPrint :: Text
    , toldCopies :: [KeyCopy]
    , toldBack :: Maybe KeyBack
    }
    deriving stock (Eq, Show)

-- | The change of key of an action.
toldBy :: Action -> Maybe KeyTold
toldBy a = told <$> keyChange (locking a)
  where
    told KeyChange{keyPrint, keyCopies, keyBack} =
        KeyTold
            (actionDigest a)
            (fromMaybe "" (prev a))
            keyPrint
            keyCopies
            keyBack

-- | Every change of key of a history, oldest first, for this member.
keysTold :: Text -> Chain -> [KeyTold]
keysTold who chain =
    map theirs $
        toList (atPoint . pointKey <$> chainCheckpoint chain)
            <> mapMaybe toldBy (chainActions chain)
  where
    theirs k = k{toldCopies = filter ((== who) . copyMember) (toldCopies k)}
    atPoint KeyThen{keyThenAt, keyThenPrev, keyThenPrint, keyThenCopies} =
        KeyTold keyThenAt keyThenPrev keyThenPrint keyThenCopies Nothing

encodeKeyTold :: KeyTold -> Value
encodeKeyTold KeyTold{toldAt, toldPrev, toldPrint, toldCopies, toldBack} =
    object
        [ "at" .= toldAt
        , "prev" .= toldPrev
        , "print" .= toldPrint
        , "copies"
            .= [ object ["for" .= copyMember, "with" .= copyWith, "copy" .= copyLocked]
               | KeyCopy{copyMember, copyWith, copyLocked} <- toldCopies
               ]
        , "back"
            .= fmap
                ( \KeyBack{backAt, backLocked} -> object ["at" .= backAt, "key" .= backLocked]
                )
                toldBack
        ]

decodeKeyTold :: Value -> Parser KeyTold
decodeKeyTold = withObject "change of key" $ \o ->
    KeyTold
        <$> o .: "at"
        <*> o .: "prev"
        <*> o .: "print"
        <*> (o .: "copies" >>= traverse copy)
        <*> (o .: "back" >>= traverse back)
  where
    copy = withObject "copy" $ \o -> KeyCopy <$> o .: "for" <*> o .: "with" <*> o .: "copy"
    back = withObject "back" $ \o -> KeyBack <$> o .: "at" <*> o .: "key"
