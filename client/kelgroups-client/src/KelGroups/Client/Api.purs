-- | The HTTP transport of the client: the group and its histories as the
-- | reader's member sees them (`GET /groups/<gid>`,
-- | `GET /groups/<gid>/kel/<prefix>[?after=<sn>]`), the reader's own
-- | history (`GET /kel/<prefix>`) and `POST /actions`; and the system
-- | clock to sign with.
module KelGroups.Client.Api
  ( httpTransport
  , askServerKey
  , systemClock
  ) where

import Prelude

import Data.Argonaut.Core (toObject, toString)
import Data.Argonaut.Parser (jsonParser)
import Data.Either (Either, hush, note)
import Data.Maybe (Maybe(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt)
import Foreign.Object as Object
import JS.BigInt (BigInt)
import KelGroups.Client.Reader (Http, Reader, readerGet, readerPost)
import KelGroups.Client.ServerKey (ServerKey, serverKey)
import KelGroups.Client.Sync (Transport)

-- | Seconds since the epoch.
foreign import systemClock :: Effect BigInt

-- | The key the server at this address (as in `newReader`) says it signs
-- | with: to be named in the first action of a group there, or in the vote
-- | that moves one there. It is the word of whoever answers at the address.
askServerKey :: Http -> String -> Aff (Either String ServerKey)
askServerKey http base = do
  r <- attempt (http { method: "GET", url: base <> "/server", session: Nothing, body: "" })
  pure do
    answer <- note "no answer" (hush r)
    text <- note "it does not say its key" do
      json <- hush (jsonParser answer.body)
      toObject json >>= Object.lookup "key" >>= toString
    serverKey text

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
