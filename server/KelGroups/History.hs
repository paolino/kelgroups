{- |
Module      : KelGroups.History
Description : How much of a member's history a member of a group reads
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

'historyShown' is the whole rule of how much of a history the member of
a group reads; the server's answers follow it and nothing else decides
it. The rule is: all of it, for everyone who is or was in the group,
later key replacements included. A person has a separate identity in
each group, so a history holds what that identity did in this one.
-}
module KelGroups.History
    ( historyShown
    ) where

import Data.Text (Text)
import KelGroups.Group (Chain)
import KelGroups.Kel (MemberKel, kelEvents)
import Keri.Kel (SignedEvent)

{- | What the member @reader@ of the group of this chain reads of a
history of one of its identities.
-}
historyShown :: Chain -> Text -> MemberKel -> [SignedEvent]
historyShown _chain _reader = kelEvents
