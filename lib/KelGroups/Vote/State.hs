{- |
Module      : KelGroups.Vote.State
Description : Vote payload shapes mirrored from the Lean model
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The vote payload (open-question set and append-only closure log) and
the single verdict site. No membership lives here, no clock, no
time-like field: the franchise is read from the GroupView on every
call.
-}
module KelGroups.Vote.State
    ( Question (..)
    , ClosureRecord (..)
    , VoteState (..)
    , emptyVoteState
    , franchise
    , franchiseSize
    , isResponsabile
    , verdictOf
    , lookupQuestion
    , closureCauseOf
    ) where

import Data.Text (Text)
import KelGroups.GroupView
    ( GroupView
    , adminCount
    , admins
    , hasAdmin
    , isAdmin
    , silentAdmins
    )
import KelGroups.Vote.Types
    ( ClosureCause (..)
    , QuestionId
    , QuestionKind (..)
    , Threshold
    , Verdict (..)
    )
import Numeric.Natural (Natural)

{- | A question as it stands while open: kind fixed at opening,
proposer recorded, and the two tallies. No time-like field exists.
-}
data Question = Question
    { questionKind :: QuestionKind
    -- ^ Fixed at opening; a permission kind carries its designee
    , questionProposer :: Text
    -- ^ Substrate member key of the proposer
    , questionAssents :: [Text]
    -- ^ Substrate member keys recorded for assent
    , questionDissents :: [Text]
    -- ^ Substrate member keys recorded for dissent
    }
    deriving stock (Eq, Ord, Show)

{- | A closure record: the question as it stood when it left the open
set, the verdict it closed under (never 'Open'), and the observable
cause. It carries no member snapshot.
-}
data ClosureRecord = ClosureRecord
    { closureQuestionId :: QuestionId
    -- ^ Which question left the open set
    , closureQuestion :: Question
    -- ^ The question as it stood at closure
    , closureVerdict :: Verdict
    -- ^ The verdict it closed under (never 'Open')
    , closureCause :: ClosureCause
    -- ^ The observable cause
    }
    deriving stock (Eq, Ord, Show)

{- | The vote payload. 'closed' is append-only: closing a question is
removing it from the open set and appending a closure record, as one
operation, never a silent deletion.
-}
data VoteState = VoteState
    { openQuestions :: [(QuestionId, Question)]
    -- ^ The open-question set
    , closed :: [ClosureRecord]
    -- ^ Append-only closure log
    }
    deriving stock (Eq, Ord, Show)

-- | The empty payload: no open questions, no closures.
emptyVoteState :: VoteState
emptyVoteState = VoteState{openQuestions = [], closed = []}

{- | The franchise: the keys of the current responsabili, members
holding the admin grant. Read from the view, never stored.
-}
franchise :: GroupView -> [Text]
franchise = admins

{- | Number of current responsabili: the argument a threshold policy
is read at.
-}
franchiseSize :: GroupView -> Natural
franchiseSize = adminCount

-- | A key is a responsabile iff it is a member holding the admin grant.
isResponsabile :: Text -> GroupView -> Bool
isResponsabile = isAdmin

{- | Who counts in a collective question: the present admins, and the
admins who went silent after voting on it. The threshold is read at
how many they are.
-}
counted :: GroupView -> Question -> [Text]
counted view question =
    admins view <> filter hasVoted (silentAdmins view)
  where
    hasVoted key =
        key `elem` questionAssents question
            || key `elem` questionDissents question

{- | The only place a verdict is decided. The threshold is consulted
only for collective questions, at the number of those who count in
this question, on both sides: recorded assents against it, then
recorded dissents against the same number, then open. Every ballot of
a collective question is read, so a ballot cast keeps counting when
whoever cast it goes silent, and silence alone never passes a
question. An admin who is silent and has not voted is not counted.
While every admin is silent a question stays open, whatever the
threshold gives.

A permission question's verdict never consults the threshold or a
tally: the designee's recorded assent makes it positive, their
recorded dissent negative, absence of both open. The ballot of a
silent designee is not read; it is read again when they return.
-}
verdictOf :: Threshold -> GroupView -> Question -> Verdict
verdictOf threshold view question = case questionKind question of
    Collective
        | allSilent -> Open
        | count (questionAssents question) >= required -> Positive
        | count (questionDissents question) >= required -> Negative
        | otherwise -> Open
      where
        required = threshold (fromIntegral (length (counted view question)))
        count :: [Text] -> Natural
        count = fromIntegral . length
    Permission designee
        | designee `elem` heard (questionAssents question) -> Positive
        | designee `elem` heard (questionDissents question) -> Negative
        | otherwise -> Open
  where
    heard = filter (`notElem` silentAdmins view)
    allSilent =
        franchiseSize view == 0 && not (null (silentAdmins view))

-- | The open question with the given id, if any; the first of its id.
lookupQuestion :: QuestionId -> VoteState -> Maybe Question
lookupQuestion qid = lookup qid . openQuestions

{- | The observable closure cause, decided from the view at closure
time. A tally is stale exactly when the deciding side records a key
that no longer holds the admin status: that closure is a franchise
change, otherwise a plain tally. An admin gone silent after voting
still holds it.
-}
closureCauseOf :: GroupView -> Question -> Verdict -> ClosureCause
closureCauseOf view question = \case
    Positive
        | all (`hasAdmin` view) (questionAssents question) -> Tally
        | otherwise -> FranchiseChange
    Negative
        | all (`hasAdmin` view) (questionDissents question) -> Tally
        | otherwise -> FranchiseChange
    Open -> Tally
