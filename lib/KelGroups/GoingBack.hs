{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.GoingBack
Description : When a device leaves what it had read for another history
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Lean @KelGroups.Sovereign.GoingBack@. A server put back from an older file
holds fewer actions than were signed. If nothing was signed on it since, it is
given them back ('KelGroups.Copy.Recover') and no device goes back. If something
was, there are two histories that are both signed, and the admins say which one
is given up: more than half of them sign that the group comes, on the other.

A device counts the admins it knew itself. In the history it is shown a few of
them could have put the others out while no server passed on what these signed.
-}
module KelGroups.GoingBack
    ( Known (..)
    , Arrived (..)
    , arrivals
    , asks
    ) where

import Data.Foldable (find)
import Data.List (mapAccumL)
import Data.Maybe (catMaybes)
import Data.Text (Text)
import KelGroups.Address (Address)
import KelGroups.Group
    ( Action (..)
    , Chain
    , Checkpoint (..)
    , Coming (..)
    , Group (..)
    , Payload (Come)
    , Stepped (..)
    , actionDigest
    , chainActions
    , chainCheckpoint
    , clockSkew
    , emptyGroup
    , moveOf
    , step
    )

-- | What a device keeps of a group it has read, to judge another history of it.
data Known = Known
    { knownAdmins :: [Text]
    -- ^ The admins there were
    , knownArrivals :: [Text]
    -- ^ Every arrival it had seen, by digest
    }
    deriving stock (Show, Eq)

-- | A group come to a server by its admins' own signatures.
data Arrived = Arrived
    { arrival :: Text
    {- ^ The signature that made more than half of the admins of that history,
    by its digest
    -}
    , arrivedOn :: Integer
    -- ^ When that was signed
    , arrivedAt :: Address
    , cameWith :: [Text]
    -- ^ Who said that the group comes there
    , signedSince :: [Text]
    -- ^ Who has signed anything after it, some more than once
    }
    deriving stock (Show, Eq)

-- | The arrivals in what a chain has of a history, oldest first.
arrivals :: Chain -> [Arrived]
arrivals chain
    | any isCome actions =
        catMaybes . snd $
            mapAccumL next start (zip actions (drop 1 (scanr (:) [] actions)))
    | otherwise = []
  where
    actions = chainActions chain
    start = maybe emptyGroup pointState (chainCheckpoint chain)
    isCome a = case payload a of
        Come{} -> True
        _ -> False
    next g (a, after) =
        let g' = stepGroup (step clockSkew g (moveOf a))
        in  ( g'
            , case payload a of
                -- one that does not bring the group stays among the others
                Come to _
                    | null (coming g') ->
                        Just
                            Arrived
                                { arrival = actionDigest a
                                , arrivedOn = time a
                                , arrivedAt = to
                                , cameWith = map comer (coming g) <> [signer a]
                                , signedSince = map signer after
                                }
                _ -> Nothing
            )

{- | The arrival a device asks about before it goes to a history that has not
the last action it knew: the first it had not seen that more than half of the
admins it knew stand by. Whoever holds the device stands by it with their yes.
With none, no yes takes the device there (Lean
@goes_back_only_with_the_admins@).
-}
asks :: Text -> Known -> [Arrived] -> Maybe Arrived
asks me Known{knownAdmins, knownArrivals} = find may
  where
    may a =
        arrival a `notElem` knownArrivals
            && length knownAdmins
                < 2
                    * length
                        ( filter
                            (\x -> x == me || x `elem` cameWith a || x `elem` signedSince a)
                            knownAdmins
                        )
