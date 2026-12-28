{- |
Module      : KelGroups.App
Description : What an application plugs into a group
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

An application keeps its own state beside the group. It is told, in
order, everything that happens to the members, and it judges the
actions that carry its data. It cannot refuse what happens to the
members; it can refuse its own actions, and a refused one is not stored.
-}
module KelGroups.App
    ( Change (..)
    , Happening (..)
    , AppRefusal (..)
    , AppRules (..)
    , noApp
    ) where

import Data.Aeson (Value)
import Data.Text (Text)
import KelGroups.GroupView (GroupView)
import KelGroups.Vote.Types (Threshold)

-- | One change to one member, or to the settings of the group.
data Change
    = Added Text
    | Removed Text
    | Granted Text
    | Revoked Text
    | -- | Everyone who went silent at the same instant
      WentSilent [Text]
    | CameBack Text
    | Configured
    deriving stock (Eq, Show)

-- | A change with the group just before it and just after it.
data Happening = Happening
    { change :: Change
    , before :: GroupView
    , after :: GroupView
    , threshold :: Threshold
    -- ^ The vote threshold in force after the change
    }

-- | A stable name for programs and a sentence for people.
data AppRefusal = AppRefusal
    { refusalClass :: Text
    , refusalDetail :: Text
    }
    deriving stock (Eq, Show)

data AppRules s = AppRules
    { appStart :: s
    , appChange :: Happening -> s -> s
    , appJudge
        :: Integer
        -> Threshold
        -> GroupView
        -> Text
        -> Value
        -> s
        -> Either AppRefusal s
    {- ^ The data of an action: first the time it was signed at, in
    seconds, the one the group was run forward to, so the same when it is
    submitted and whenever the history is read again. The view has the
    signer present
    -}
    }

-- | An application that keeps nothing and accepts any data.
noApp :: AppRules ()
noApp =
    AppRules
        { appStart = ()
        , appChange = \_ s -> s
        , appJudge = \_ _ _ _ _ s -> Right s
        }
