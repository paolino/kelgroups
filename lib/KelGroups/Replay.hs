{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Replay
Description : Running a group and its application over a history
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The application sees a group only through what a step reports: every
happening in order, and, for its own data, the view the action is
judged on. This module is the one place that order is written, for the
server's admission, for reopening a store and for a member who
rebuilds a group from fetched KELs.
-}
module KelGroups.Replay
    ( applyStep
    , replayChain
    , ReplayError (..)
    , replayGroup
    , From (..)
    , lineOf
    , advanceTo
    ) where

import Control.Monad (foldM, forM_, unless)
import Data.Bifunctor (first)
import Data.List (sort)
import Data.List qualified as List
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import KelGroups.App
    ( AppRefusal
    , AppRules (..)
    , Happening
    )
import KelGroups.Checkpoint (checkpointPrint)
import KelGroups.Group
    ( Action (..)
    , Chain
    , Checkpoint (..)
    , Group
    , GroupRefusal
    , Move (..)
    , Payload (..)
    , Stepped (..)
    , Vouching (..)
    , actionDigest
    , advance
    , chainActions
    , chainCheckpoint
    , chainFrom
    , chainId
    , clockSkew
    , decodeAction
    , emptyGroup
    , fromCheckpoint
    , goingOn
    , moveOf
    , step
    , vouching
    )
import KelGroups.Kel
    ( MemberKel
    , Standing (..)
    , kelEvents
    , standsFrom
    )
import Keri.Event (Event (..), eventSequenceNumber)
import Keri.Kel (SignedEvent (..))

-- | The application told what happened, in order.
told :: AppRules s -> [Happening] -> s -> s
told rules happenings s =
    List.foldl' (flip (appChange rules)) s happenings

{- | The application state after one step: what happened up to the
action, then its judgement of the action's data if it carries any,
then what the action changed. A refusal is the application's.
-}
applyStep
    :: AppRules s -> Move -> Stepped -> s -> Either AppRefusal s
applyStep
    rules
    Move{mover, moveTime, moved}
    Stepped{passed, stepView, stepThreshold, caused}
    s0 = do
        let s1 = told rules passed s0
        s2 <- case moved of
            App d ->
                appJudge rules moveTime stepThreshold stepView mover d s1
            _ -> pure s1
        pure (told rules caused s2)

{- | The group and application state of a chain, replayed. Fails with
the digest of the first action the application refuses. A checkpoint is only of
a group whose content is locked, so of one the application here knows nothing
of what was before, as it knew nothing then ("KelGroups.Reading" does).
-}
replayChain
    :: AppRules s
    -> Chain
    -> Either (Text, AppRefusal) (Group, s)
replayChain rules chain =
    foldM
        one
        (maybe emptyGroup pointState (chainCheckpoint chain), appStart rules)
        (chainActions chain)
  where
    one (g, s) a = do
        let move = moveOf a
            stepped = step clockSkew g move
        s' <-
            either (Left . (actionDigest a,)) Right $
                applyStep rules move stepped s
        pure (stepGroup stepped, s')

-- | Why fetched KELs do not give the group asked for.
data ReplayError
    = -- | A fetched KEL holds an interaction that is no group action
      ReplayNotGroupAction Text Int
    | -- | An action of the line is in none of the KELs
      ReplayGap Text
    | -- | An action of the group, or the head, is off the line
      ReplayNotOnLine Text
    | -- | Two actions of the group extend this one
      ReplayFork Text
    | -- | An action breaks a group rule at its position
      ReplayRuleBroken Text GroupRefusal
    | -- | The application refuses an action of the line
      ReplayAppRefused Text AppRefusal
    | -- | Not enough admins have signed for the checkpoint: these have not
      ReplayNotVouched [Text]
    | -- | The history of this identity goes on from elsewhere
      ReplayNotFromThere Text
    deriving stock (Show, Eq)

{- | The group with this id and head, rebuilt from fetched KELs only.
Interactions of other groups in those KELs are ignored. The line is
walked back from the head to the genesis, then forward past the head
to its end; every action of the group must be on it, and each must
meet the group rules at its position.
-}
replayGroup
    :: AppRules s
    -> Map Text MemberKel
    -> Text
    -> Text
    -> Either ReplayError (Group, s)
replayGroup rules kels g h = do
    chain <- lineOf Founding kels g h
    either
        (\(d, r) -> Left (ReplayAppRefused d r))
        Right
        (replayChain rules chain)

-- | Where a reader begins.
data From
    = -- | At the founding, with every history whole
      Founding
    | {- | At a checkpoint the reader made of what they had read themselves, so
      that they could forget the history before
      -}
      Own Checkpoint
    | {- | At one they were given, for which more of its admins must have signed
      than have not. Who they are is for the reader to know ('vouching')
      -}
      Given Checkpoint
    deriving stock (Show, Eq)

{- | The same line, as far as the group rules judge it: from the genesis, or
from a checkpoint of the group, whatever the server says of it. The histories
of those in the checkpoint go on from where it has them, all others being
whole ("KelGroups.Checkpoint").
-}
lineOf
    :: From
    -> Map Text MemberKel
    -> Text
    -> Text
    -> Either ReplayError Chain
lineOf beginning kels g h = do
    forM_ (Map.toAscList kels) $ \(pfx, kel) ->
        unless (standsFrom kel == Map.lookup pfx stands) $
            Left (ReplayNotFromThere pfx)
    everyAction <- traverse decoded interactions
    let byDigest =
            Map.fromList [(actionDigest a, a) | a <- everyAction]
        ofGroup = filter ((== g) . gid) everyAction
        children =
            Map.fromListWith
                (<>)
                [(before, [a]) | a <- ofGroup, Just before <- [prev a]]
        fuel = length ofGroup
    (begun, upTo) <-
        case point of
            Just c | pointHead c == h -> pure (Left c, [])
            _ -> do
                end <-
                    maybe (Left (ReplayGap h)) Right $ Map.lookup h byDigest
                unless (gid end == g) $ Left (ReplayNotOnLine h)
                back byDigest fuel end []
    beyond <- forward children fuel h
    let line = upTo <> beyond
        onLine =
            Set.fromList (map actionDigest (foldr (:) line begun))
        off =
            sort
                [ actionDigest a
                | a <- ofGroup
                , actionDigest a `Set.notMember` onLine
                ]
    mapM_ (Left . ReplayNotOnLine) (take 1 off)
    chain <-
        first (\(a, r) -> ReplayRuleBroken (actionDigest a) r) $
            either
                (goingOn people . fromCheckpoint)
                (chainFrom people)
                begun
                line
    unless (chainId chain == g) $ Left (ReplayNotOnLine h)
    case beginning of
        Given c -> do
            let Vouching{notVouching, vouchedEnough} =
                    vouching
                        (pointState c)
                        (pointHead c)
                        (checkpointPrint c)
                        (chainActions chain)
            unless vouchedEnough $ Left (ReplayNotVouched notVouching)
        _ -> pure ()
    pure chain
  where
    point = case beginning of
        Founding -> Nothing
        Own c -> Just c
        Given c -> Just c
    people = (`Map.lookup` kels)
    stands =
        Map.fromList
            [(standingPrefix s, s) | Just c <- [point], s <- pointPeople c]
    interactions =
        [ (pfx, se)
        | (pfx, kel) <- Map.toList kels
        , se@SignedEvent{event = Interaction{}} <- kelEvents kel
        ]
    decoded (pfx, se) =
        either
            ( const $
                Left
                    ( ReplayNotGroupAction
                        pfx
                        (eventSequenceNumber (event se))
                    )
            )
            Right
            (decodeAction se)
    back byDigest n a after = case prev a of
        -- only a genesis has no prev, and its group is its signer
        Nothing -> Right (Right a, after)
        Just before
            | Just c <- point
            , pointHead c == before ->
                Right (Left c, a : after)
            | n <= (0 :: Int) ->
                Left (ReplayNotOnLine (actionDigest a))
            | otherwise -> case Map.lookup before byDigest of
                Nothing -> Left (ReplayGap before)
                Just b
                    | gid b /= g ->
                        Left (ReplayNotOnLine (actionDigest a))
                    | otherwise ->
                        back byDigest (n - 1) b (a : after)
    forward children n from = case Map.lookup from children of
        Nothing -> Right []
        Just [a]
            | n < 0 -> Left (ReplayNotOnLine (actionDigest a))
            | otherwise ->
                (a :) <$> forward children (n - 1) (actionDigest a)
        Just _ -> Left (ReplayFork from)

{- | The group as it looks at a later time with no new action: who is
silent by then and which proposals have fallen due, the application
told of each. It records nothing.
-}
advanceTo
    :: AppRules s -> Integer -> (Group, s) -> (Group, s)
advanceTo rules t (g, s) =
    let (g', happenings) = advance t g
    in  (g', told rules happenings s)
