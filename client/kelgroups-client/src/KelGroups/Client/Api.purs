-- | The HTTP transport of the client: the group and its histories as the
-- | reader's member sees them (`GET /groups/<gid>`,
-- | `GET /groups/<gid>/kel/<prefix>[?after=<sn>]`), the reader's own
-- | history (`GET /kel/<prefix>`) and `POST /actions`; and the system
-- | clock to sign with.
module KelGroups.Client.Api
  ( httpTransport
  , systemClock
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Effect (Effect)
import JS.BigInt (BigInt)
import KelGroups.Client.Reader (Reader, readerGet, readerPost)
import KelGroups.Client.Sync (Transport)

-- | Seconds since the epoch.
foreign import systemClock :: Effect BigInt

-- | The transport of a signed-in reader.
httpTransport :: Reader -> Transport
httpTransport r =
  { getIndex: \g -> readerGet r ("/groups/" <> g)
  , getKel: \g prefix after -> readerGet r ("/groups/" <> g <> "/kel/" <> prefix <> query after)
  , getOwnKel: \prefix -> readerGet r ("/kel/" <> prefix)
  , postAction: readerPost r "/actions"
  }
  where
  query = case _ of
    Just sn -> "?after=" <> show sn
    Nothing -> ""
