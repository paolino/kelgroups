-- | A whole group in one file, and its start at another server.
-- |
-- | A copy is `{"copy": "kelgroups 1", "group": <id>, "kels": [[<signed
-- | event>, ..], ..]}`, as `KelGroups.Copy` on the server writes it.
-- | `readCopy` checks every signature of it and performs every action, as
-- | after a sync, so that a person sees which group a file holds before
-- | doing anything with it. That everything in it is true does not say
-- | that nothing came after it.
module KelGroups.Client.Copy
  ( downloadCopy
  , readCopy
  , startCopy
  , StartRefusal
  , Start
  ) where

import Prelude

import Data.Argonaut.Core (toObject, toString)
import Data.Argonaut.Parser (jsonParser)
import Data.Array as Array
import Data.Either (Either(..), hush, note)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect.Aff (Aff, attempt)
import Effect.Exception (message)
import Foreign.Object as Object
import KelGroups.Client.Address (Address, address)
import KelGroups.Client.Exact (exactArray, exactObject, exactString, parseExact)
import KelGroups.Client.Group (GroupId, GroupView, Payload(..), decodeAction, replayGroup)
import KelGroups.Client.Kel
  ( Digest
  , SyncRefusal(..)
  , decodeSignedEvent
  , kelPrefix
  , validateKel
  , everyHistory
  )
import KelGroups.Client.Reader (Reader, readerGet, readerPost)
import Keri.Kel (SignedEvent)

-- | The copy of a group, for a current member of it.
downloadCopy :: Reader -> GroupId -> Aff (Either SyncRefusal String)
downloadCopy r g = attempt (readerGet r ("/groups/" <> g <> "/copy")) <#> case _ of
  Left e -> Left (Transport { status: 0, detail: message e })
  Right { status: 200, body } -> Right body
  Right { status, body } -> Left (Transport { status, detail: body })

-- | The group a copy holds, checked from its first event on.
readCopy :: String -> Either SyncRefusal GroupView
readCopy text = do
  { group, histories } <- lmap (notACopy <<< ("not a copy of a group: " <> _)) (decodeCopy text)
  kels <- everyHistory (map validateKel histories)
  let byPrefix = Map.fromFoldable (map (\k -> Tuple (kelPrefix k) k) kels)
  unless (Map.size byPrefix == Array.length kels)
    $ Left (notACopy "a history given twice")
  start <- note (notACopy "the first action of the group is missing")
    (genesisOf group histories)
  replayGroup group start byPrefix
  where
  notACopy detail = Transport { status: 200, detail }

decodeCopy
  :: String
  -> Either String { group :: GroupId, histories :: Array (Array SignedEvent) }
decodeCopy text = do
  o <- parseExact text >>= note "not an object" <<< exactObject
  unless (Array.sort (Object.keys o) == [ "copy", "group", "kels" ])
    $ Left "other fields than copy, group and kels"
  format <- note "copy" (Object.lookup "copy" o >>= exactString)
  unless (format == "kelgroups 1") $ Left ("of another kind: " <> format)
  group <- note "group" (Object.lookup "group" o >>= exactString)
  kels <- note "kels" (Object.lookup "kels" o >>= exactArray)
  histories <- traverse
    (\k -> note "a history that is not a list" (exactArray k) >>= traverse decodeSignedEvent)
    kels
  pure { group, histories }

-- | The digest of the action that founded the group.
genesisOf :: GroupId -> Array (Array SignedEvent) -> Maybe Digest
genesisOf g = Array.findMap founding <<< Array.concat
  where
  founding se = case decodeAction se of
    Right { gid, digest, payload: Genesis _ _ } | gid == g -> Just digest
    _ -> Nothing

-- | What the server said to a copy it did not start: its class, and what
-- | it is about, for `notMovedHere` the address the group did move to, empty
-- | when it did not move. Status 0 is no answer.
type StartRefusal = { status :: Int, error :: String, detail :: String }

-- | What a copy started: `waits` is the address the server waits for the
-- | group at, until the admins say there that it comes; none when it serves
-- | the group already.
type Start = { waits :: Maybe Address }

-- | Start the group of a copy on this server, where the admins moved it.
startCopy :: Reader -> String -> Aff (Either StartRefusal Start)
startCopy r text = attempt (readerPost r "/groups" text) <#> case _ of
  Left e -> Left { status: 0, error: "", detail: message e }
  Right { status: 200 } -> Right { waits: Nothing }
  Right answer@{ status: 202, body } -> case hush (address (textOf "waits" body)) of
    Just at -> Right { waits: Just at }
    Nothing -> refused answer
  Right answer -> refused answer
  where
  refused { status, body } = Left
    { status, error: textOf "error" body, detail: textOf "detail" body }
  textOf k body = fromMaybe "" do
    o <- hush (jsonParser body) >>= toObject
    Object.lookup k o >>= toString

lmap :: forall a b c. (a -> b) -> Either a c -> Either b c
lmap f = case _ of
  Left a -> Left (f a)
  Right c -> Right c
