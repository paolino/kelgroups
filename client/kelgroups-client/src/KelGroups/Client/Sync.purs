-- | Sync of a group against a server, over an injectable `Transport`.
-- |
-- | `sync` reads the group index (where to look, never evidence),
-- | fetches every KEL it names, validates each and replays the group.
-- | With a previous view it refreshes: a KEL whose tip did not move is
-- | kept, a moved one is extended by `?after=<local s>` only and must
-- | chain onto the local tip (else `HistoryRewritten`), a new prefix is
-- | fetched whole; validated history is never re-fetched or rewritten.
-- | KELs of a group are read as the group shows them. When the index says
-- | that the group moved to another server, the history has to say so too.
-- |
-- | The index carries what the server signs of the group. It never refuses a
-- | sync, the history is proved without it: `syncHeard` gives its worth
-- | beside the view, for whoever keeps the server's answers.
-- |
-- | A KEL fetched for an index entry must validate as that prefix, and the
-- | index must name each prefix once; otherwise the sync is refused, so no
-- | answer can stand in for a held or another fetched KEL.
-- |
-- | `submit` posts a signed action and, when no answer arrives, resends
-- | the identical bytes, at most three times in all; only the server's
-- | admission is taken at its word, anything else is settled from the
-- | signer's own history (`taken`). `act` signs a
-- | payload against a view at the clock's time, submits it and, on a 409 for a stale head or
-- | tip, refreshes, re-validates and signs again against the new view,
-- | at most five rounds. Nothing local changes on an answer: an own
-- | action becomes history only when a later sync sees it in the server's
-- | KEL and on the chain.
module KelGroups.Client.Sync
  ( Response
  , Transport
  , Submission(..)
  , taken
  , sync
  , syncHeard
  , submit
  , act
  ) where

import Prelude

import Data.Argonaut.Core (Json, toArray, toNumber, toObject, toString)
import Data.Argonaut.Parser (jsonParser)
import JS.BigInt (BigInt)
import KelGroups.Client.Exact (exactArray, parseExact)
import Data.Array as Array
import Data.Either (Either(..), either, note)
import Data.Int as Int
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Aff (Aff, attempt)
import Effect.Class (liftEffect)
import Effect.Exception (message)
import Foreign.Object as Object
import KelGroups.Client.Group
  ( GroupId
  , GroupView
  , Payload
  , Signer
  , Word
  , closedFor
  , waitedFor
  , decodeAction
  , replayGroup
  , signAction
  , viewRecord
  , wordOf
  )
import KelGroups.Client.Kel
  ( Digest
  , Prefix
  , SyncRefusal(..)
  , decodeSignedEvent
  , encodeSignedEvent
  , extendKel
  , kelEvents
  , kelPrefix
  , kelSn
  , kelTip
  , validateKel
  )
import KelGroups.Client.Said (Said, saidIn)
import Keri.Event (eventDigest, eventPrefix, eventSequenceNumber)
import Keri.Kel (SignedEvent)

-- | An HTTP answer: status and body.
type Response = { status :: Int, body :: String }

-- | How the client reaches the server, reading as one member: `getOwnKel`
-- | answers only that identity, so sign with its key. A transport failure
-- | (no answer) is an error of the `Aff`.
type Transport =
  { getIndex :: GroupId -> Aff Response
  , getKel :: GroupId -> Prefix -> Maybe Int -> Aff Response
  , getOwnKel :: Prefix -> Aff Response
  , postAction :: String -> Aff Response
  }

-- | What a submission came to. `said` is what the server signed of it, as it
-- | came: keep it, it counts when it holds with the key the group accepts.
data Submission
  -- | the action is taken
  = Admitted { group :: GroupId, head :: String, prefix :: Prefix, sn :: Int, said :: Maybe Said }
  -- | it is not in the signer's history; this came back
  | Refused { status :: Int, error :: String, said :: Maybe Said }
  -- | it is not in the signer's history; nothing came back
  | Unanswered
  -- | the history could not be read: ask `taken` later
  | Unknown { digest :: Digest, why :: SyncRefusal }

derive instance eqSubmission :: Eq Submission

instance showSubmission :: Show Submission where
  show = case _ of
    Admitted a -> "Admitted " <> show a
    Refused r -> "Refused " <> show r
    Unanswered -> "Unanswered"
    Unknown u -> "Unknown " <> show u.digest <> " " <> show u.why

type Index =
  { head :: String
  , kels :: Array { prefix :: Prefix, tip :: String }
  , movedTo :: Maybe String
  , waits :: Maybe String
  , said :: Maybe Said
  }

-- | Sync a group: from scratch, or refreshing a previous view.
sync :: Transport -> GroupId -> Maybe GroupView -> Aff (Either SyncRefusal GroupView)
sync t g previous = map (map _.view) (syncHeard t g previous)

-- | The same, with what the server's signed answer is worth beside it.
syncHeard
  :: Transport
  -> GroupId
  -> Maybe GroupView
  -> Aff (Either SyncRefusal { view :: GroupView, word :: Word })
syncHeard t g previous = do
  r <- fetch (t.getIndex g)
  case r >>= parseIndex of
    Left refusal -> pure (Left refusal)
    Right index -> do
      fetched <- traverse kelOf index.kels
      pure do
        kels <- Array.catMaybes <$> sequenceEither fetched
        view <- replayGroup g index.head (Map.union (Map.fromFoldable kels) known)
        shown <- case index.movedTo of
          Nothing -> pure view
          Just to -> note
            (Transport { status: 200, detail: "index: moved to " <> to <> ", which its history does not say" })
            (closedFor to view)
        -- that a server waits cannot be seen in the history: it is its word
        held <- case index.waits of
          Nothing -> pure shown
          Just at -> note
            (Transport { status: 200, detail: "index: waits at " <> at <> ", which is not an address" })
            (waitedFor at shown)
        pure { view: held, word: wordOf held index.said }
  where
  known = case previous of
    Just v -> (viewRecord v).kels
    Nothing -> Map.empty

  kelOf { prefix, tip } = case Map.lookup prefix known of
    Just local
      | kelTip local == tip -> pure (Right (Just (Tuple prefix local)))
      | otherwise -> do
          r <- fetch (t.getKel g prefix (Just (kelSn local)))
          pure do
            body <- r
            events <- either' (\_ -> Left (HistoryRewritten { prefix, s: kelSn local + 1 })) (decodeEvents body)
            kel <- extendKel local events
            pure (Just (Tuple prefix kel))
    Nothing -> do
      r <- fetch (t.getKel g prefix Nothing)
      pure do
        body <- r
        events <- either'
          (\e -> Left (KelInvalid { prefix, s: 0, reason: "notDecodable: " <> e }))
          (decodeEvents body)
        if Array.null events then pure Nothing
        else do
          kel <- validateKel events
          if kelPrefix kel == prefix then pure (Just (Tuple prefix kel))
          else Left (KelInvalid { prefix, s: 0, reason: "prefixMismatch" })

either' :: forall e a b. (e -> Either b a) -> Either e a -> Either b a
either' f = case _ of
  Left e -> f e
  Right a -> Right a

sequenceEither :: forall e a. Array (Either e a) -> Either e (Array a)
sequenceEither = traverse identity

-- | A 200 body, or the refusal for a failed or refused request.
fetch :: Aff Response -> Aff (Either SyncRefusal String)
fetch request = do
  r <- attempt request
  pure case r of
    Left e -> Left (Transport { status: 0, detail: message e })
    Right { status: 200, body } -> Right body
    Right { status, body } -> Left (Transport { status, detail: body })

parseIndex :: String -> Either SyncRefusal Index
parseIndex body = lmapIndex do
  json <- jsonParser body
  o <- note "not an object" (toObject json)
  head <- note "head" (Object.lookup "head" o >>= toString)
  entries <- note "kels" (Object.lookup "kels" o >>= toArray)
  kels <- traverse entry entries
  let prefixes = map _.prefix kels
  unless (Array.length (Array.nub prefixes) == Array.length prefixes)
    $ Left "a prefix listed twice"
  pure
    { head
    , kels
    , movedTo: Object.lookup "movedTo" o >>= toString
    , waits: Object.lookup "waits" o >>= toString
    , said: saidIn json
    }
  where
  entry j = do
    e <- note "kels entry" (toObject j)
    prefix <- note "prefix" (Object.lookup "prefix" e >>= toString)
    tip <- note "tip" (Object.lookup "tip" e >>= toString)
    pure { prefix, tip }
  lmapIndex = case _ of
    Left e -> Left (Transport { status: 200, detail: "index: " <> e })
    Right x -> Right x

decodeEvents :: String -> Either String (Array SignedEvent)
decodeEvents body = do
  json <- parseExact body
  xs <- note "not an array" (exactArray json)
  traverse decodeSignedEvent xs

-- | Post a signed action; resend the identical bytes when no answer
-- | arrives, three attempts in all. The server's admission of this action
-- | is a yes. After anything else, whatever it looks like, the signer's
-- | own history says: the action is there, it was taken; it is not, and
-- | the answer or the silence stands; the history cannot be read either,
-- | and the outcome is `Unknown`.
submit :: Transport -> SignedEvent -> Aff Submission
submit t se = go 3
  where
  body = encodeSignedEvent se
  prefix = eventPrefix se.event
  digest = eventDigest se.event
  go n = do
    r <- attempt (t.postAction body)
    case r of
      Left _
        | n > 1 -> go (n - 1)
        | otherwise -> settle Unanswered
      Right res -> case admission digest res of
        Just admitted -> pure admitted
        Nothing -> settle (refused res)
  settle otherwise_ = taken t prefix digest <#> case _ of
    Right true -> Admitted
      { group: either (const "") _.gid (decodeAction se)
      , head: digest
      , prefix
      , sn: eventSequenceNumber se.event
      , said: Nothing
      }
    Right false -> otherwise_
    Left why -> Unknown { digest, why }

-- | The server's admission of the action of this digest, if the answer
-- | is that.
admission :: Digest -> Response -> Maybe Submission
admission digest { status, body } = do
  unless (status == 200) Nothing
  o <- objectOf body
  group <- Object.lookup "group" o >>= toString
  head <- Object.lookup "head" o >>= toString
  unless (head == digest) Nothing
  prefix <- Object.lookup "prefix" o >>= toString
  sn <- Object.lookup "sn" o >>= toNumber >>= Int.fromNumber
  pure (Admitted { group, head, prefix, sn, said: said body })

-- | What any other answer says, for the person to read.
refused :: Response -> Submission
refused { status, body } = Refused
  { status
  , error: fromMaybe "" (objectOf body >>= Object.lookup "error" >>= toString)
  , said: said body
  }

said :: String -> Maybe Said
said body = case jsonParser body of
  Right json -> saidIn json
  Left _ -> Nothing

objectOf :: String -> Maybe (Object.Object Json)
objectOf body = case jsonParser body of
  Right json -> toObject json
  Left _ -> Nothing

-- | Sign against the view, submit, and on a 409 for a stale head or tip
-- | refresh and sign again against the new view; five rounds at most,
-- | the last outcome returned. A refusal of the refresh stops it: nothing
-- | more is signed or sent.
-- |
-- | `clock` gives the seconds to sign with; the server refuses a time
-- | ahead of its own clock or too far behind it.
act
  :: Effect BigInt
  -> Transport
  -> Signer
  -> GroupView
  -> Payload
  -> Aff (Either SyncRefusal Submission)
act clock t s view0 p = go 5 view0
  where
  go n view = do
    now <- liftEffect clock
    case signAction s now view p of
      Left r -> pure (Left r)
      Right se -> do
        outcome <- submit t se
        case outcome of
          Refused { status: 409, error }
            | n > 1 && (error == "prevNotHead" || error == "notTipSuccessor") -> do
                r <- sync t (viewRecord view).group (Just view)
                case r of
                  Left why -> pure (Left why)
                  Right view' -> go (n - 1) view'
          _ -> pure (Right outcome)

-- | Whether the action of this digest is in the identity's own history.
taken :: Transport -> Prefix -> Digest -> Aff (Either SyncRefusal Boolean)
taken t prefix digest = do
  r <- fetch (t.getOwnKel prefix)
  pure do
    body <- r
    events <- either'
      (\e -> Left (KelInvalid { prefix, s: 0, reason: "notDecodable: " <> e }))
      (decodeEvents body)
    kel <- validateKel events
    unless (kelPrefix kel == prefix)
      $ Left (KelInvalid { prefix, s: 0, reason: "prefixMismatch" })
    pure (Array.any (\se -> eventDigest se.event == digest) (kelEvents kel))
