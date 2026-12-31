{-# LANGUAGE NamedFieldPuns #-}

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
    , How (..)
    , StartRefusal (..)
    , Started (..)
    , startGroup
    , putAway
    ) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Data.Aeson (Encoding, Value, withObject, (.:))
import Data.Aeson.Encoding (list, pair, pairs, text)
import Data.Aeson.Types (parseEither)
import Data.Bifunctor (first)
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
import KelGroups.Group
    ( Action (..)
    , Chain
    , Coming (..)
    , Group (..)
    , GroupIndex (..)
    , Hosted (..)
    , actionDigest
    , chainActions
    , chainGroup
    , chainPeople
    , groupIndex
    , movedAway
    , rebuildChains
    )
import KelGroups.Kel
    ( KelRefusal (NewerKind)
    , MemberKel
    , kelEvents
    , kelHome
    , kelPrefix
    , replayKel
    )
import KelGroups.Kel.Codec
    ( decodeSignedEvent
    , encodeSignedEvent
    , exactKeys
    )
import KelGroups.ServerKey (ServerKey)
import Keri.Event (eventDigest)
import Keri.Kel (SignedEvent (..))

-- | The histories of the identities of one group.
data Copy = Copy
    { copyGroup :: Text
    , copyKels :: [[SignedEvent]]
    }
    deriving stock (Show, Eq)

format :: Text
format = "kelgroups 1"

encodeCopy :: Copy -> Encoding
encodeCopy Copy{copyGroup, copyKels} =
    pairs $
        pair "copy" (text format)
            <> pair "group" (text copyGroup)
            <> pair "kels" (list (list encodeSignedEvent) copyKels)

decodeCopy :: Value -> Either String Copy
decodeCopy v = do
    (g, kels) <- parseEither fields v
    Copy g <$> traverse (traverse decodeSignedEvent) kels
  where
    fields = withObject "copy of a group" $ \o -> do
        exactKeys "copy of a group" ["copy", "group", "kels"] o
        f <- o .: "copy"
        unless (f == format) $
            fail ("copy: not " <> show format)
        (,) <$> o .: "group" <*> o .: "kels"

-- | The copy of a hosted group.
copyOf :: Hosted -> Text -> Maybe Copy
copyOf Hosted{hostedKels, hostedChains} g = do
    chain <- Map.lookup g hostedChains
    pure
        Copy
            { copyGroup = g
            , copyKels =
                map kelEvents $
                    mapMaybe
                        ((`Map.lookup` hostedKels) . fst)
                        (indexKels (groupIndex hostedKels chain))
            }

-- | Whether a start is what the admins voted or was asked for regardless.
data How
    = -- | Only at the address the recorded history moves the group to
      Continue
    | {- | Wherever its history ends, by whoever runs the server. A group that is
      served here goes on with more actions (Lean @Server.regain@): none that
      is recorded here goes
      -}
      Recover
    | {- | From the history the admins are to choose, on a server that holds
      nothing of the group ('putAway'): wherever that history ends, it waits
      for them to say that the group comes (Lean @Server.startOver@)
      -}
      Over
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
startOn key now here how hosted Copy{copyGroup, copyKels} = do
    when (served && how /= Recover || present && how == Over) $
        Left StillServed
    -- once an admin has said it, the group waits for this copy
    when (how == Continue && signedFor) $ Left SignedToComeHere
    (newer, copied) <- foldM one (Nothing, Map.empty) copyKels
    grown <- forM copied $ \kel -> case Map.lookup (kelPrefix kel) kept of
        Nothing -> pure (kel, kelEvents kel)
        Just old -> continued old kel
    -- a history that is only newer is said once no other has a fault
    mapM_ Left newer
    {- The copy carries the group itself: what this server holds does not
    complete it, so that who sends less learns nothing of what is here -}
    sent <- first BadLine (rebuildChains copied)
    given <- maybe (Left noGroup) Right $ Map.lookup copyGroup sent
    -- a copy that parts from what is recorded here says that it does
    forM_ recorded $ \old ->
        mapM_ (Left . Diverges) (parted old given)
    {- A server that the group left takes only every action it has recorded
    of it, and so does one that serves it, Lean @Server.covered@: parting is
    seen just above, so the longer history has them all. A member's own history is joined as at any
    waiting server. -}
    when (how == Continue && hadLeft || served) $
        forM_ recorded $ \old ->
            unless (length (chainActions given) >= length (chainActions old)) $
                Left LacksRecorded
    let ofGroup = Map.union (Map.map fst grown) kept
    chains <- first BadLine (rebuildChains ofGroup)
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
            Over -> here
            _ -> Nothing
        since = case how of
            Recover
                | served -> Map.lookup copyGroup (hostedSince hosted)
                | otherwise -> place
            _ -> here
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
            , startedDrops = if present then [] else Map.keys mine
            , startedAdds = concatMap snd grown
            }
  where
    noGroup = BadLine "no genesis of the group"
    present = Map.member copyGroup (hostedChains hosted)
    served = present && isNothing waited && isNothing moved
    waited = Map.lookup copyGroup (hostedWaits hosted)
    moved = movedAway hosted copyGroup
    -- Lean @Server.departed@
    hadLeft =
        present
            && (isJust moved || Set.member copyGroup (hostedLeft hosted))
    recorded = Map.lookup copyGroup (hostedChains hosted)

    parted old new =
        listToMaybe
            [ signer x
            | (x, y) <- zip (chainActions old) (chainActions new)
            , actionDigest x /= actionDigest y
            ]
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
    one (newer, seen) events = do
        replayed <- case events of
            [] -> Left (NotOfThisGroup T.empty)
            e : es -> Right (replayKel e es)
        case replayed of
            Left NewerKind -> pure (Just (BadHistory NewerKind), seen)
            Left refusal -> Left (BadHistory refusal)
            Right kel -> do
                let pfx = kelPrefix kel
                when (kelHome kel /= copyGroup || Map.member pfx seen) $
                    Left (NotOfThisGroup pfx)
                pure (newer, Map.insert pfx kel seen)

{- | A server without a group, and the identities whose histories go with it.
Nothing does this by itself: whoever runs a server puts a history away for
another one that the admins are to choose.
-}
putAway :: Text -> Hosted -> (Hosted, [Text])
putAway g Hosted{hostedKels, hostedChains, hostedSince, hostedWaits, hostedLeft} =
    ( Hosted
        { hostedKels = others
        , hostedChains = Map.delete g hostedChains
        , hostedSince = Map.delete g hostedSince
        , hostedWaits = Map.delete g hostedWaits
        , hostedLeft = Set.delete g hostedLeft
        }
    , Map.keys mine
    )
  where
    (mine, others) = Map.partition ((== g) . kelHome) hostedKels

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
