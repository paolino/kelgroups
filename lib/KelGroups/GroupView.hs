{- |
Module      : KelGroups.GroupView
Description : Read-only view of a group for an application
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What a group shows its application and the vote machine: its members,
who holds the admin status, and who is present. It exposes queries
only, and it carries no capability to return or change a group: a fold
handed a 'GroupView' can read standing and can produce nothing but its
own payload.

Two facts are kept apart. /Admin status/ is what the roster says, and
money consequences follow it: a silent admin who is removed still has
to be wound up. A /present admin/ is an admin who has not gone silent,
and only present admins vote: 'isAdmin', 'admins' and 'adminCount'
mean present admins.
-}
module KelGroups.GroupView
    ( GroupView
    , groupView
    , members
    , isMember
    , isAdmin
    , admins
    , adminCount
    , hasAdmin
    , silentAdmins
    , present
    ) where

import Data.Text (Text)
import Numeric.Natural (Natural)

{- | An immutable view of a group. The constructor is not exported: a
view is built by 'groupView' only.
-}
data GroupView = GroupView
    { viewMembers :: [Text]
    , viewStatus :: [Text]
    , viewPresent :: [Text]
    }
    deriving stock (Eq, Show)

{- | A view from the members, the admins by status and the members
present. An admin is a member holding the status, in the given order;
the filter keeps the view right for any input.
-}
groupView :: [Text] -> [Text] -> [Text] -> GroupView
groupView ms as heard =
    GroupView
        { viewMembers = ms
        , viewStatus = filter (`elem` ms) as
        , viewPresent = heard
        }

-- | The current members.
members :: GroupView -> [Text]
members = viewMembers

-- | Is the key a current member?
isMember :: Text -> GroupView -> Bool
isMember k = elem k . viewMembers

-- | Is the key a present admin?
isAdmin :: Text -> GroupView -> Bool
isAdmin k = elem k . admins

-- | The franchise: the present admins, in the roster's order.
admins :: GroupView -> [Text]
admins v = filter (`elem` viewPresent v) (viewStatus v)

-- | The size of the franchise.
adminCount :: GroupView -> Natural
adminCount = fromIntegral . length . admins

-- | Does the key hold the admin status, silent or not?
hasAdmin :: Text -> GroupView -> Bool
hasAdmin k = elem k . viewStatus

-- | The admins who went silent, in the roster's order.
silentAdmins :: GroupView -> [Text]
silentAdmins v =
    filter (`notElem` viewPresent v) (viewStatus v)

-- | The members who have not gone silent, admins or not.
present :: GroupView -> [Text]
present v = filter (`elem` viewPresent v) (viewMembers v)
