{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE TupleSections #-}

{- |
Module      : KelGroups.Copy
Description : A whole group, taken to another server
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A copy of a group is the history of everyone who acted in it or was
added to it. Nothing in it is taken on trust: a server that is given one
checks every signature and performs every action of it by the same rules
as if they reached it one at a time, and the group it ends up with is a
group like any other (Lean @Server.start@).

The wire form is

> {"copy": "kelgroups 1", "group": <id>, "kels": [[<signed event>, ..], ..]}

A group that has grown too large goes with a checkpoint ("KelGroups.Checkpoint")
and what was signed after it, each history from where the checkpoint has it:

> { "copy": "kelgroups 2", "group": <id>, "checkpoint": <checkpoint>
> , "kels": [[<signed event>, ..], ..] }

It is taken only when more admins have signed for that checkpoint, among the
actions in the copy, than have not (Lean @Brief.given@). Who the admins are the
checkpoint itself says: a server cannot tell a group from one that somebody
made up with the same identifier, and that is for the members to see, who know
their admins.

A copy says nothing of whether it is the latest. A server continues a
group when its recorded history reaches a move of its admins to the
address and the key of that server. Given any other copy, it keeps it and
waits until more than half of all the admins have said that the group
comes (Lean @Server.start@). A recovery starts a copy without them:
whoever runs the server asks for it, knowing that another server may
still have the group. A group so recovered goes on accepting the key it
had, until its admins accept the one of this server.
-}
module KelGroups.Copy
    ( Copy (..)
    , encodeCopy
    , decodeCopy
    , copyOf
    , copySince
    , How (..)
    , StartRefusal (..)
    , Started (..)
    , startGroup
    ) where

import Control.Monad (foldM, forM, forM_, guard, unless, when)
import Data.Aeson (Encoding, Value, withObject, (.:))
import Data.Aeson.Encoding (list, pair, pairs, text, value)
import Data.Aeson.Types (parseEither)
import Data.Bifunctor (first)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe
    ( fromMaybe
    , isJust
    , isNothing
    , listToMaybe
    , mapMaybe
    )
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import KelGroups.Address (Address)
import KelGroups.Checkpoint
    ( checkpointPrint
    , decodeCheckpoint
    , encodeCheckpoint
    )
import KelGroups.Group
    ( Action (..)
    , Chain
    , Checkpoint (..)
    , Coming (..)
    , Group (..)
    , GroupIndex (..)
    , Hosted (..)
    , Vouching (..)
    , actionDigest
    , chainActions
    , chainCheckpoint
    , chainCount
    , chainGroup
    , chainPeople
    , cutAt
    , groupIndex
    , movedAway
    , rebuildChains
    , vouching
    )
import KelGroups.Kel
    ( KelRefusal (NewerKind)
    , MemberKel
    , Standing (..)
    , fromStanding
    , kelEvents
    , kelHome
    , kelPrefix
    , replayKel
    , replayOn
    , standsFrom
    )
import KelGroups.Kel.Codec
    ( decodeSignedEvent
    , encodeSignedEvent
    , exactKeys
    )
import KelGroups.ServerKey (ServerKey)
import Keri.Event (eventDigest, eventPrefix, eventSequenceNumber)
import Keri.Kel (SignedEvent (..))

-- | The histories of the identities of one group.
data Copy = Copy
    { copyGroup :: Text
    , copyCheckpoint :: Maybe Checkpoint
    -- ^ From which the histories go on, instead of from their start
    , copyKels :: [[SignedEvent]]
    -- ^ None empty: whoever did nothing since is in the checkpoint alone
    }
    deriving stock (Show, Eq)

encodeCopy :: Copy -> Encoding
encodeCopy Copy{copyGroup, copyCheckpoint, copyKels} =
    pairs $
        pair
            "copy"
            (text (maybe "kelgroups 1" (const "kelgroups 2") copyCheckpoint))
            <> pair "group" (text copyGroup)
            <> foldMap (pair "checkpoint" . value . encodeCheckpoint) copyCheckpoint
            <> pair "kels" (list (list encodeSignedEvent) copyKels)

decodeCopy :: Value -> Either String Copy
decodeCopy v = do
    (g, point, kels) <- parseEither fields v
    Copy g
        <$> traverse decodeCheckpoint point
        <*> traverse (traverse decodeSignedEvent) kels
  where
    fields = withObject "copy of a group" $ \o -> do
        f <- o .: "copy"
        case f :: Text of
            "kelgroups 1" -> do
                exactKeys "copy of a group" ["copy", "group", "kels"] o
                (,Nothing,) <$> o .: "group" <*> o .: "kels"
            "kelgroups 2" -> do
                exactKeys "copy of a group" ["copy", "group", "checkpoint", "kels"] o
                (\g c k -> (g, Just c, k))
                    <$> o .: "group"
                    <*> o .: "checkpoint"
                    <*> o .: "kels"
            _ -> fail "copy: neither kelgroups 1 nor kelgroups 2"

-- | The copy of a hosted group.
copyOf :: Hosted -> Text -> Maybe Copy
copyOf Hosted{hostedKels, hostedChains} g = do
    chain <- Map.lookup g hostedChains
    pure
        Copy
            { copyGroup = g
            , copyCheckpoint = chainCheckpoint chain
            , copyKels =
                filter (not . null) . map kelEvents $
                    mapMaybe
                        ((`Map.lookup` hostedKels) . fst)
                        (indexKels (groupIndex hostedKels chain))
            }

{- | A shorter copy of the same: this checkpoint of the group, and only what
was signed after it. Nothing when it is not one of this history.
-}
copySince :: Checkpoint -> Copy -> Maybe Copy
copySince point copy = do
    guard (pointGroup point == copyGroup copy)
    kels <- traverse since (copyKels copy)
    pure
        copy
            { copyCheckpoint = Just point
            , copyKels = filter (not . null) kels
            }
  where
    stands = Map.fromList [(standingPrefix s, s) | s <- pointPeople point]
    since = \case
        [] -> Just []
        events@(e : _) -> case Map.lookup (eventPrefix (event e)) stands of
            Nothing -> Just events
            Just s -> do
                let (before, after) =
                        span ((<= standingSn s) . eventSequenceNumber . event) events
                guard $
                    null before
                        || fmap (eventDigest . event) (listToMaybe (reverse before))
                            == Just (standingTip s)
                pure after

-- | Whether a start is what the admins voted or was asked for regardless.
data How
    = -- | Only at the address the recorded history moves the group to
      Continue
    | -- | Wherever its history ends, by whoever runs the server
      Recover
    deriving stock (Show, Eq)

-- | Why a copy is refused. A refused copy changes nothing.
data StartRefusal
    = -- | The group is being served here
      StillServed
    | {- | An admin has said that the group comes here: no other copy of it
      is taken
      -}
      SignedToComeHere
    | {- | The group left this server, and the copy lacks actions that are
      recorded of it here
      -}
      LacksRecorded
    | -- | These admins have not signed for the checkpoint, and are too many
      NotVouched [Text]
    | -- | A history that breaks the KERI rule
      BadHistory KelRefusal
    | {- | A history of an identity made for another group, never in this
      one, or given twice
      -}
      NotOfThisGroup Text
    | -- | A history that parts from what this server recorded of it
      Diverges Text
    | -- | The actions are not one line that meets the rules
      BadLine String
    | -- | The last action is ahead of the server's clock
      CopyAhead
    | {- | A server without an address cannot wait for a group at one; the
      history moves it to this address, or to none
      -}
      NotMovedHere (Maybe Address)
    deriving stock (Show, Eq)

-- | What a start leads to.
data Started = Started
    { startedHosted :: Hosted
    , startedChain :: Chain
    , startedDrops :: [Text]
    -- ^ Identities whose history here is replaced
    , startedAdds :: [SignedEvent]
    -- ^ The events to store, each history in order
    }

{- | Lean @Server.start@ at the clock @now@ on the server with this key
reached at @here@. Refused while the group is served here. The identities made for
a group that was never here are taken from the copy alone, so that
nobody hosted beforehand can stop it; those of a group that comes back
go on from what was recorded here.

What a refusal tells of this server is only for somebody who has the
history of the group: a copy that no server would take is refused for
what is wrong in it, whether the group was ever here or not.
-}
startGroup
    :: ServerKey
    -> Integer
    -> Maybe Address
    -> How
    -> Hosted
    -> Copy
    -> Either StartRefusal Started
startGroup key now here how hosted copy =
    first (`fromMaybe` anywhere) (startOn key now here how hosted copy)
  where
    anywhere =
        either
            Just
            (const Nothing)
            (startOn key now Nothing Recover empty copy)
    empty = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty

startOn
    :: ServerKey
    -> Integer
    -> Maybe Address
    -> How
    -> Hosted
    -> Copy
    -> Either StartRefusal Started
startOn key now here how hosted Copy{copyGroup, copyCheckpoint, copyKels} = do
    when (present && isNothing waited && isNothing moved) $
        Left StillServed
    -- once an admin has said it, the group waits for this copy
    when (how == Continue && signedFor) $ Left SignedToComeHere
    unless (all ((== copyGroup) . pointGroup) copyCheckpoint) $
        Left (NotOfThisGroup copyGroup)
    stands <-
        first BadHistory . fmap Map.fromList $
            forM (foldMap pointPeople copyCheckpoint) $ \s ->
                (standingPrefix s,) <$> fromStanding s
    (newer, told) <- foldM (one stands) (Nothing, Map.empty) copyKels
    let copied = Map.union told stands
        fresh = Map.map (\kel -> (kel, kelEvents kel)) copied
        with onto = forM copied $ \kel ->
            maybe
                (pure (kel, kelEvents kel))
                (`onto` kel)
                (Map.lookup (kelPrefix kel) kept)
    fromStart <- if whole then with continued else pure fresh
    -- a history that is only newer is said once no other has a fault
    mapM_ Left newer
    {- The copy carries the group itself: what this server holds does not
    complete it, so that who sends less learns nothing of what is here -}
    sent <- first BadLine (rebuildChains points copied)
    given <- maybe (Left noGroup) Right $ Map.lookup copyGroup sent
    forM_ copyCheckpoint $ \c -> do
        let Vouching{notVouching, vouchedEnough} =
                vouching
                    (pointState c)
                    (pointHead c)
                    (checkpointPrint c)
                    (chainActions given)
        unless vouchedEnough $ Left (NotVouched notVouching)
    -- a copy that parts from what is recorded here says that it does
    forM_ recorded $ \old ->
        mapM_ (Left . Diverges) (parted old given)
    {- A server that the group left takes only every action it has recorded
    of it, Lean @Server.covered@: parting is seen just above, so the longer
    history has them all. A member's own history is joined as at any
    waiting server. -}
    when (how == Continue && hadLeft) $
        forM_ recorded $ \old ->
            unless (chainCount given >= chainCount old) $
                Left LacksRecorded
    {- What is recorded here stays, and the copy only adds to it, once the two
    are the same group at a place that both have -}
    Onto{ontoKels, ontoPoints, ontoDrops, ontoGrown} <- case recorded of
        Just old
            | whole -> pure (Onto kept Map.empty [] fromStart)
            | chainCount given < first' old -> Left LacksRecorded
            | chainCount old < first' given ->
                -- nothing here can say that it goes on from what is here
                if how == Recover
                    then pure (instead fresh)
                    else Left LacksRecorded
            | otherwise -> do
                let at = max (first' old) (first' given)
                unless (cutAt copied given at == cutAt kept old at) $
                    Left (Diverges copyGroup)
                Onto kept (pointOf old) [] <$> with joined
        Nothing -> pure (instead fresh)
    let ofGroup = Map.union (Map.map fst ontoGrown) ontoKels
    chains <- first BadLine (rebuildChains ontoPoints ofGroup)
    chain <- maybe (Left noGroup) Right $ Map.lookup copyGroup chains
    -- A copy is not a way around the limit on who waits
    let strangers = Map.keysSet copied `Set.difference` chainPeople chain
    unless (Set.null strangers) $
        Left (NotOfThisGroup (Set.findMin strangers))
    let Group{lastTime, place, acceptedKey} = chainGroup chain
    unless (lastTime <= now) $ Left CopyAhead
    unless (how == Recover || isJust here) $ Left (NotMovedHere place)
    {- A history that does not move the group to this address and this key
    is taken too: the group then waits for its admins to say that it comes -}
    let waitsAt = case how of
            Continue | place /= here || acceptedKey /= key -> here
            _ -> Nothing
        since = case how of
            Continue -> here
            Recover -> place
    pure
        Started
            { startedHosted =
                Hosted
                    { hostedKels = Map.union ofGroup others
                    , hostedChains =
                        Map.insert copyGroup chain (hostedChains hosted)
                    , hostedSince =
                        Map.alter (const since) copyGroup (hostedSince hosted)
                    , hostedWaits =
                        Map.alter (const waitsAt) copyGroup (hostedWaits hosted)
                    , hostedLeft =
                        (if isJust waitsAt && hadLeft then Set.insert else Set.delete)
                            copyGroup
                            (hostedLeft hosted)
                    }
            , startedChain = chain
            , startedDrops = ontoDrops
            , startedAdds = concatMap snd ontoGrown
            }
  where
    noGroup = BadLine "no genesis of the group"
    present = Map.member copyGroup (hostedChains hosted)
    waited = Map.lookup copyGroup (hostedWaits hosted)
    moved = movedAway hosted copyGroup
    -- Lean @Server.departed@
    hadLeft =
        present
            && (isJust moved || Set.member copyGroup (hostedLeft hosted))
    recorded = Map.lookup copyGroup (hostedChains hosted)

    -- the copy alone, whatever was here
    instead = Onto Map.empty points (Map.keys mine)
    points = foldMap (Map.singleton copyGroup) copyCheckpoint
    pointOf = foldMap (Map.singleton copyGroup) . chainCheckpoint
    -- the first place at which a history has the whole group
    first' = maybe 1 pointCount . chainCheckpoint
    -- both histories are here from their start
    whole =
        isNothing copyCheckpoint && isNothing (recorded >>= chainCheckpoint)
    parted old new =
        listToMaybe
            [ who
            | ((x, who), (y, _)) <-
                Map.elems $ Map.intersectionWith (,) (places old) (places new)
            , x /= y
            ]
    -- the action at each place that is known, with its signer
    places chain =
        Map.fromList $
            [ (pointCount c, (pointHead c, pointGroup c))
            | Just c <- [chainCheckpoint chain]
            ]
                <> zip
                    [1 + maybe 0 pointCount (chainCheckpoint chain) ..]
                    [(actionDigest a, signer a) | a <- chainActions chain]
    signedFor =
        or
            [ comeTo c == there && comeKey c == key
            | Just there <- [waited]
            , Just chain <- [Map.lookup copyGroup (hostedChains hosted)]
            , c <- coming (chainGroup chain)
            ]
    (mine, others) =
        Map.partition ((== copyGroup) . kelHome) (hostedKels hosted)
    kept = if present then mine else Map.empty
    one stands (newer, seen) events = do
        replayed <- case events of
            [] -> Left (NotOfThisGroup T.empty)
            e : es -> Right $
                case Map.lookup (eventPrefix (event e)) stands of
                    Just kel -> replayOn kel events
                    Nothing -> replayKel e es
        case replayed of
            Left NewerKind -> pure (Just (BadHistory NewerKind), seen)
            Left refusal -> Left (BadHistory refusal)
            Right kel -> do
                let pfx = kelPrefix kel
                when (kelHome kel /= copyGroup || Map.member pfx seen) $
                    Left (NotOfThisGroup pfx)
                pure (newer, Map.insert pfx kel seen)

-- | What a copy is added to, and what of it is new there.
data Onto = Onto
    { ontoKels :: Map Text MemberKel
    , ontoPoints :: Map Text Checkpoint
    , ontoDrops :: [Text]
    , ontoGrown :: Map Text (MemberKel, [SignedEvent])
    }

{- | Two histories of one identity, when one of them starts from a checkpoint:
the old one, with what the new one has after it.
-}
joined
    :: MemberKel
    -> MemberKel
    -> Either StartRefusal (MemberKel, [SignedEvent])
joined old new = do
    when (or (Map.intersectionWith (/=) (told old) (told new))) parts
    let more =
            [ e
            | e <- kelEvents new
            , Just (eventSequenceNumber (event e))
                > (fst <$> Map.lookupMax (told old))
            ]
    either (const parts) (pure . (,more)) (replayOn old more)
  where
    parts = Left (Diverges (kelPrefix old))
    told kel =
        Map.fromList $
            [(standingSn s, standingTip s) | Just s <- [standsFrom kel]]
                <> [ (eventSequenceNumber (event e), eventDigest (event e))
                   | e <- kelEvents kel
                   ]

{- | The longer of two histories of one identity, and what it adds to the
first, or a refusal when neither continues the other.
-}
continued
    :: MemberKel
    -> MemberKel
    -> Either StartRefusal (MemberKel, [SignedEvent])
continued old new = do
    unless (and (zipWith same (kelEvents old) (kelEvents new))) $
        Left (Diverges (kelPrefix old))
    pure $ case drop (length (kelEvents old)) (kelEvents new) of
        [] -> (old, [])
        more -> (new, more)
  where
    same a b = eventDigest (event a) == eventDigest (event b)
