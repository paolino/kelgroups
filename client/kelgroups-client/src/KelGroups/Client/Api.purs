-- | The HTTP transport of the client: `GET /groups/<gid>`,
-- | `GET /kel/<prefix>[?after=<sn>]` and `POST /actions` against a server
-- | base URL (empty for the page's own origin), and the system clock to
-- | sign with.
module KelGroups.Client.Api
  ( httpTransport
  , systemClock
  ) where

import Prelude

import Data.Maybe (Maybe(..))
import Effect (Effect)
import JS.BigInt (BigInt)
import FFI.Fetch as Fetch
import KelGroups.Client.Sync (Transport)

-- | Seconds since the epoch.
foreign import systemClock :: Effect BigInt

-- | The transport over `fetch` to a server at `base`.
httpTransport :: String -> Transport
httpTransport base =
  { getIndex: \g -> get ("/groups/" <> g)
  , getKel: \prefix after -> get ("/kel/" <> prefix <> query after)
  , postAction: \body -> Fetch.fetch (base <> "/actions") { method: "POST", body }
  }
  where
  get path = Fetch.fetch (base <> path) { method: "GET", body: "" }
  query = case _ of
    Just sn -> "?after=" <> show sn
    Nothing -> ""
