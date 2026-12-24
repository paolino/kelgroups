-- | The group as a client replays it from validated member KELs, in the
-- | words of the Lean model (`KelGroups.Sovereign`). The rules are
-- | `KelGroups.Client.Rules`; this module is the wire form and the walk
-- | of the chain.
-- |
-- | A group action is an interaction in its signer's KEL whose `a` holds
-- | exactly one group anchor, in the wire form of `KelGroups.Group`:
-- |
-- |     {"payload": {"t": "genesis", "config": <config>}, "time": <seconds>}
-- |     {"group": <id>, "payload": <payload>, "prev": <head>, "time": <seconds>}
-- |
-- | a `<config>` being
-- | `{"silence": n, "threshold": {"den": n, "num": n, "t": "atLeast"}, "wait": n}`
-- | (or `"moreThan"`), and a non-genesis payload one of
-- | `{"member": <prefix>, "t": "add"}`,
-- | `{"mutation": <mutation>, "t": "propose"}`,
-- | `{"proposal": <digest>, "t": "approve"}`, `{"t": "leave"}`,
-- | `{"t": "present"}` and `{"data": <any>, "t": "app"}`, where a mutation
-- | is `{"member": <prefix>, "t": "remove"}` (likewise `grant`, `revoke`,
-- | `elect`), `{"config": <config>, "t": "configure"}` or
-- | `{"t": "move", "to": <address>}`. A genesis names
-- | no group: its group id is its signer's identifier, whose inception
-- | says that it founds one. Every other member's inception names it.
-- |
-- | `replayGroup` walks `prev` from a head back to the genesis by local
-- | lookup (Lean `ChainLine`), follows the actions that extend that head
-- | to the end of the line, and steps the group checking at each position
-- | the group conditions of Lean `Admissible`, the founder and every
-- | added identity made for this group, an added identity counting
-- | as hosted when its KEL is among the validated ones. The server's clock
-- | is not checked: times only have to not go back. `signAction` signs a
-- | payload against a view: `p` is the signer's validated tip, `prev` the
-- | view head, the time the clock's, never before the group's last action.
module KelGroups.Client.Group
  ( GroupId
  , module Rules
  , Action
  , GroupView
  , viewRecord
  , Signer
  , decodeAction
  , encodeAnchor
  , replayGroup
  , closedFor
  , signAction
  ) where

import Prelude

import Control.Monad.Rec.Class (Step(..), tailRec)
import Data.Argonaut.Core (Json, fromObject, fromString)
import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Either (Either(..), note)
import Data.Foldable (minimum)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import FFI.TextEncoder (encodeUtf8)
import FFI.TweetNaCl as NaCl
import FFI.Uint8Array as U8
import Foreign.Object (Object)
import Foreign.Object as Object
import JS.BigInt (BigInt)
import KelGroups.Client.Address (Address, address, addressText)
import KelGroups.Client.Exact
  ( Exact
  , exactInteger
  , exactObject
  , exactString
  , parseExact
  , valueExact
  )
import KelGroups.Client.Rules
  ( Config
  , Mutation(..)
  , Payload(..)
  , Roster
  , State
  , ThresholdRule(..)
  , admit
  , clockSkew
  , emptyState
  )
import KelGroups.Client.Rules (Config, Mutation(..), Payload(..), Roster(..), State, ThresholdRule(..)) as Rules
import KelGroups.Client.Kel
  ( Digest
  , Prefix
  , SyncRefusal(..)
  , ValidatedKel
  , anchor
  , anchorText
  , eventText
  , interaction
  , kelEvents
  , kelHome
  , kelKeys
  , kelSn
  , kelTip
  )
import Keri.Cesr.DerivationCode (DerivationCode(..))
import Keri.Cesr.Encode as Cesr
import Keri.Event (Event(..))
import Keri.Kel (SignedEvent)

-- | A group identifier: the SAID of the group's genesis action.
type GroupId = String

-- | Lean `Action`: a group action and the event it was decoded from.
type Action =
  { signer :: Prefix
  , gid :: GroupId
  , p :: Digest
  , payload :: Payload
  , prev :: Maybe Digest
  , time :: BigInt
  , digest :: Digest
  , sn :: Int
  }

-- | A group as replayed from a refusal-free sync: its head, its chain
-- | (genesis first), its roster and the rest of its state as of the last
-- | action (parameters, open proposals, who is present), and the validated
-- | KELs it came from. `movedTo` is where the group went when the server it
-- | was read from no longer records anything of it.
newtype GroupView = GroupView
  { group :: GroupId
  , head :: Digest
  , chain :: Array Action
  , roster :: Roster
  , state :: State
  , kels :: Map Prefix ValidatedKel
  , movedTo :: Maybe Address
  }

derive instance eqGroupView :: Eq GroupView

instance showGroupView :: Show GroupView where
  show (GroupView v) =
    "GroupView " <> v.group <> " head=" <> v.head <> " " <> show v.roster

-- | What a view holds, read-only: a `GroupView` is built only by
-- | `replayGroup`.
viewRecord
  :: GroupView
  -> { group :: GroupId, head :: Digest, chain :: Array Action, roster :: Roster, state :: State, kels :: Map Prefix ValidatedKel, movedTo :: Maybe Address }
viewRecord (GroupView v) = v

-- | The view of a group that its server says has moved to this address. Its
-- | word is taken only when the history moves the group there.
closedFor :: String -> GroupView -> Maybe GroupView
closedFor to (GroupView v) = case v.state.place of
  Just a | addressText a == to -> Just (GroupView v { movedTo = Just a })
  _ -> Nothing

-- | Who signs: an identifier and its Ed25519 secret key (tweetnacl form).
type Signer = { prefix :: Prefix, secretKey :: Uint8Array }

-- | The group action an interaction carries.
decodeAction :: SignedEvent -> Either String Action
decodeAction se = case se.event of
  Interaction d -> case d.anchors of
    [ held ] -> do
      { gid, payload, prev, time } <- parseExact (anchorText held) >>= parseAnchor d.prefix
      pure
        { signer: d.prefix
        , gid
        , p: d.priorDigest
        , payload
        , prev
        , time
        , digest: d.digest
        , sn: d.sequenceNumber
        }
    _ -> Left "a must hold exactly one anchor"
  _ -> Left "not an interaction"

parseAnchor
  :: Digest
  -> Exact
  -> Either String { gid :: GroupId, payload :: Payload, prev :: Maybe Digest, time :: BigInt }
parseAnchor founder json = do
  o <- object "group anchor" json
  payload <- field o "payload" >>= parsePayload
  time <- natural o "time"
  case payload of
    Genesis _ -> do
      exactKeys "genesis anchor" [ "payload", "time" ] o
      pure { gid: founder, payload, prev: Nothing, time }
    _ -> do
      exactKeys "group anchor" [ "group", "prev", "payload", "time" ] o
      gid <- field o "group" >>= string "group"
      prev <- field o "prev" >>= string "prev"
      pure { gid, payload, prev: Just prev, time }

parsePayload :: Exact -> Either String Payload
parsePayload json = do
  o <- object "payload" json
  t <- field o "t" >>= string "t"
  case t of
    "genesis" -> do
      exactKeys "genesis payload" [ "t", "config" ] o
      Genesis <$> (field o "config" >>= parseConfig)
    "add" -> do
      exactKeys "add payload" [ "t", "member" ] o
      Add <$> (field o "member" >>= string "member")
    "propose" -> do
      exactKeys "propose payload" [ "t", "mutation" ] o
      Propose <$> (field o "mutation" >>= parseMutation)
    "approve" -> do
      exactKeys "approve payload" [ "t", "proposal" ] o
      Approve <$> (field o "proposal" >>= string "proposal")
    "leave" -> Leave <$ exactKeys "leave payload" [ "t" ] o
    "present" -> Present <$ exactKeys "present payload" [ "t" ] o
    "app" -> do
      exactKeys "app payload" [ "t", "data" ] o
      App <<< valueExact <$> field o "data"
    other -> Left ("unknown payload " <> show other)

parseMutation :: Exact -> Either String Mutation
parseMutation json = do
  o <- object "mutation" json
  t <- field o "t" >>= string "t"
  let
    member = do
      exactKeys "mutation" [ "t", "member" ] o
      field o "member" >>= string "member"
  case t of
    "remove" -> Remove <$> member
    "grant" -> Grant <$> member
    "revoke" -> Revoke <$> member
    "elect" -> Elect <$> member
    "configure" -> do
      exactKeys "mutation" [ "t", "config" ] o
      Configure <$> (field o "config" >>= parseConfig)
    "move" -> do
      exactKeys "mutation" [ "t", "to" ] o
      MoveTo <$> (field o "to" >>= string "to" >>= address)
    other -> Left ("unknown mutation " <> show other)

parseConfig :: Exact -> Either String Config
parseConfig json = do
  o <- object "config" json
  exactKeys "config" [ "silence", "wait", "threshold" ] o
  silence <- natural o "silence"
  wait <- natural o "wait"
  threshold <- field o "threshold" >>= parseRule
  pure { silence, wait, threshold }
  where
  parseRule j = do
    o <- object "threshold" j
    exactKeys "threshold" [ "t", "num", "den" ] o
    t <- field o "t" >>= string "t"
    num <- natural o "num"
    den <- natural o "den"
    case t of
      "atLeast" -> pure (AtLeast num den)
      "moreThan" -> pure (MoreThan num den)
      other -> Left ("unknown threshold " <> show other)

-- | A field holding a whole number that is not negative.
natural :: Object Exact -> String -> Either String BigInt
natural o k = field o k >>= note (k <> ": not a natural number") <<< exactInteger

-- | The anchor of an action of group `g` extending head `h`, signed at
-- | `time`, written as the server writes it: keys in code point order,
-- | application data included, and whole numbers in full. A genesis names
-- | no group and no head.
encodeAnchor :: GroupId -> Digest -> BigInt -> Payload -> Json
encodeAnchor g h time payload = anchor case payload of
  Genesis _ -> obj
    [ Tuple "payload" (payloadJson payload)
    , Tuple "time" (whole time)
    ]
  _ -> obj
    [ Tuple "group" (fromString g)
    , Tuple "payload" (payloadJson payload)
    , Tuple "prev" (fromString h)
    , Tuple "time" (whole time)
    ]

-- | A whole number of any size among JavaScript values: only `canonical`
-- | reads it.
foreign import whole :: BigInt -> Json

payloadJson :: Payload -> Json
payloadJson = case _ of
  Genesis c -> obj [ Tuple "config" (configJson c), tag "genesis" ]
  Add x -> obj [ Tuple "member" (fromString x), tag "add" ]
  Propose m -> obj [ Tuple "mutation" (mutationJson m), tag "propose" ]
  Approve i -> obj [ Tuple "proposal" (fromString i), tag "approve" ]
  Leave -> obj [ tag "leave" ]
  Present -> obj [ tag "present" ]
  App d -> obj [ Tuple "data" d, tag "app" ]

mutationJson :: Mutation -> Json
mutationJson = case _ of
  Remove x -> member "remove" x
  Grant x -> member "grant" x
  Revoke x -> member "revoke" x
  Elect x -> member "elect" x
  Configure c -> obj [ Tuple "config" (configJson c), tag "configure" ]
  MoveTo a -> obj [ tag "move", Tuple "to" (fromString (addressText a)) ]
  where
  member t x = obj [ Tuple "member" (fromString x), tag t ]

configJson :: Config -> Json
configJson c = obj
  [ Tuple "silence" (whole c.silence)
  , Tuple "threshold" (ruleJson c.threshold)
  , Tuple "wait" (whole c.wait)
  ]
  where
  ruleJson = case _ of
    AtLeast n d -> ruled "atLeast" n d
    MoreThan n d -> ruled "moreThan" n d
  ruled t n d = obj
    [ Tuple "den" (whole d), Tuple "num" (whole n), tag t ]

tag :: String -> Tuple String Json
tag t = Tuple "t" (fromString t)

obj :: Array (Tuple String Json) -> Json
obj = fromObject <<< Object.fromFoldable

-- | Walk from `head` back to the genesis of group `g` by local lookup
-- | among the group actions of the validated KELs: a digest found nowhere
-- | is a `Gap`; one found in another group makes the action holding it,
-- | or the head itself, `NotOnLine`; the walk ends only at the genesis
-- | of `g`. Then follow the actions extending the line past `head` to
-- | its end, require every action of the group to be on that one line
-- | (else `NotOnLine`, naming the smallest such digest), and step the
-- | group checking the group conditions at each position (else
-- | `RuleViolation`). An interaction that is no group action refuses the
-- | KEL that holds it.
replayGroup
  :: GroupId -> Digest -> Map Prefix ValidatedKel -> Either SyncRefusal GroupView
replayGroup g h kels = do
  everyAction <- Array.concat <$> traverse groupActions (Map.toUnfoldable kels)
  let
    actions = Array.filter (\a -> a.gid == g) everyAction
    byDigest = Map.fromFoldable (map (\a -> Tuple a.digest a) everyAction)
    children = Map.fromFoldableWith (flip (<>))
      (Array.mapMaybe (\a -> map (\pr -> Tuple pr [ a ]) a.prev) actions)
    fuel = Array.length actions
  back <- walkBack byDigest fuel
  line <- forward children fuel back
  let
    onLine = Set.fromFoldable (map _.digest line)
    off = Array.filter (\a -> not (Set.member a.digest onLine)) actions
  case minimum (map _.digest off) of
    Just d -> Left (NotOnLine { digest: d })
    Nothing -> pure unit
  state <- fold line
  pure $ GroupView
    { group: g
    , head: maybe' h (map _.digest (Array.last line))
    , chain: line
    , roster: state.roster
    , state
    , kels
    , movedTo: Nothing
    }
  where
  maybe' d = case _ of
    Just x -> x
    Nothing -> d

  groupActions (Tuple pfx kel) =
    traverse
      ( \se -> case decodeAction se of
          Right a -> Right a
          Left _ -> Left (KelInvalid { prefix: pfx, s: snOf se, reason: "notAGroupAction" })
      )
      (Array.filter isInteraction (kelEvents kel))

  walkBack byDigest fuel = case Map.lookup h byDigest of
    Nothing -> Left (Gap { missing: h })
    Just a0
      | a0.gid /= g -> Left (NotOnLine { digest: h })
      | otherwise -> tailRec go { a: a0, acc: [ a0 ], n: fuel }
    where
    go { a, acc, n }
      | n < 0 = Done (Left (NotOnLine { digest: a.digest }))
      | otherwise = case a.prev of
          -- only a genesis has no prev, and a genesis of g is its founder's
          Nothing -> Done (Right acc)
          Just pr -> case Map.lookup pr byDigest of
            Nothing -> Done (Left (Gap { missing: pr }))
            Just b
              | b.gid /= g -> Done (Left (NotOnLine { digest: a.digest }))
              | otherwise -> Loop { a: b, acc: Array.cons b acc, n: n - 1 }

  forward children fuel back = tailRec go { line: back, n: fuel }
    where
    go { line, n } = case Array.last line of
      Nothing -> Done (Right line)
      Just end -> case Map.lookup end.digest children of
        Nothing -> Done (Right line)
        Just [ a ]
          | n < 0 -> Done (Left (NotOnLine { digest: a.digest }))
          | otherwise -> Loop { line: Array.snoc line a, n: n - 1 }
        Just as -> case minimum (map _.digest as) of
          Just d -> Done (Left (NotOnLine { digest: d }))
          Nothing -> Done (Right line)

  home x = kelHome <$> Map.lookup x kels

  fold line
    | Array.null line = Left (Gap { missing: h })
    | otherwise = tailRec go { s: emptyState, i: 0 }
        where
        go { s, i } = case Array.index line i of
          Nothing -> Done (Right s)
          Just a -> case admit clockSkew home g s (moveOf a) of
            Left cls -> Done (Left (RuleViolation { digest: a.digest, class: cls }))
            Right s' -> Loop { s: s', i: i + 1 }

  moveOf a = { id: a.digest, signer: a.signer, time: a.time, payload: a.payload }

isInteraction :: SignedEvent -> Boolean
isInteraction se = case se.event of
  Interaction _ -> true
  _ -> false

snOf :: SignedEvent -> Int
snOf se = case se.event of
  Inception d -> d.sequenceNumber
  Rotation d -> d.sequenceNumber
  Interaction d -> d.sequenceNumber
  Receipt d -> d.sequenceNumber

-- | Sign a payload against a view: an interaction on the signer's
-- | validated tip (`p`) whose anchor extends the view head (`prev`),
-- | signed with the signer's key at its index among the current keys. Its
-- | time is `now` (seconds), or the group's last recorded time when `now`
-- | is before it. A signer whose KEL is not in the view, or whose key is not a
-- | current key, signs nothing (`NotSigner`).
signAction :: Signer -> BigInt -> GroupView -> Payload -> Either SyncRefusal SignedEvent
signAction s now (GroupView v) payload = do
  let notSigner = NotSigner { prefix: s.prefix }
  kel <- note notSigner (Map.lookup s.prefix v.kels)
  let key = Cesr.encode { code: Ed25519PubKey, raw: U8.slice 32 64 s.secretKey }
  index <- note notSigner (Array.elemIndex key (kelKeys kel))
  let
    event = interaction
      { prefix: s.prefix
      , sequenceNumber: kelSn kel + 1
      , priorDigest: kelTip kel
      , anchors: [ encodeAnchor v.group v.head (max now v.state.lastTime) payload ]
      }
    signature = Cesr.encode
      { code: Ed25519Sig
      , raw: NaCl.sign (encodeUtf8 (eventText event)) s.secretKey
      }
  pure { event, signatures: [ { index, signature } ] }

object :: String -> Exact -> Either String (Object Exact)
object what = note (what <> ": not an object") <<< exactObject

string :: String -> Exact -> Either String String
string what = note (what <> ": not a string") <<< exactString

field :: Object Exact -> String -> Either String Exact
field o k = note ("missing " <> k) (Object.lookup k o)

exactKeys :: String -> Array String -> Object Exact -> Either String Unit
exactKeys what labels o =
  unless (Array.sort (Object.keys o) == Array.sort labels)
    $ Left (what <> ": fields must be exactly " <> show labels)
