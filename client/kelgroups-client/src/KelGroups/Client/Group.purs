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
-- | (or `"moreThan"`), with `"rules": n` when the version of the
-- | application's rules is not the first, and a non-genesis payload one of
-- | `{"member": <prefix>, "t": "add"}`,
-- | `{"mutation": <mutation>, "t": "propose"}`,
-- | `{"proposal": <digest>, "t": "approve"}`, `{"t": "leave"}`,
-- | `{"t": "present"}`, `{"at": <digest>, "print": <digest>, "t": "vouch"}`
-- | and `{"data": <any>, "t": "app"}`, where a mutation
-- | is `{"member": <prefix>, "t": "remove"}` (likewise `grant`, `revoke`,
-- | `elect`), `{"config": <config>, "t": "configure"}` or
-- | `{"t": "move", "to": <address>}`. A genesis names
-- | no group: its group id is its signer's identifier, whose inception
-- | says that it founds one. Every other member's inception names it.
-- |
-- | In a group that has a key an anchor may also hold `"locked"`, what the
-- | members alone read, and `"key"`, a new key of the group:
-- |
-- |     {"back": null | {"at": <digest>, "key": <locked>},
-- |      "copies": [{"copy": <locked>, "for": <prefix>, "with": <key>}],
-- |      "print": <fingerprint>}
-- |
-- | bytes being base64url. `replayGroup` asks what the server asks: that
-- | the last key was made for those who should read, and for nobody else.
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
  , Locking
  , KeyChange
  , KeyCopy
  , KeyBack
  , Holder
  , noLocking
  , GroupView
  , viewRecord
  , Signer
  , decodeAction
  , encodeAnchor
  , replayGroup
  , closedFor
  , waitedFor
  , Word(..)
  , wordOf
  , signAction
  , signLocked
  ) where

import Prelude

import Control.Monad.Rec.Class (Step(..), tailRec)
import Data.Argonaut.Core (Json, fromArray, fromNumber, fromObject, fromString, jsonNull)
import Data.Array as Array
import Data.ArrayBuffer.Types (Uint8Array)
import Data.Either (Either(..), hush, note)
import Data.Foldable (all, minimum)
import Data.Map (Map)
import Data.Map as Map
import Data.Int as Int
import Data.Int.Bits ((.&.))
import Data.Maybe (Maybe(..), isJust, isNothing, maybe)
import Data.String.CodeUnits as CU
import Data.String.Pattern (Pattern(..))
import Data.Set as Set
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import FFI.TextEncoder (encodeUtf8)
import FFI.TweetNaCl as NaCl
import FFI.Uint8Array as U8
import Foreign.Object (Object)
import Foreign.Object as Object
import JS.BigInt (BigInt)
import JS.BigInt as BigInt
import KelGroups.Client.Address (Address, address, addressText)
import KelGroups.Client.Exact
  ( Exact
  , exactArray
  , exactInteger
  , exactObject
  , exactRaw
  , exactString
  , parseExact
  , valueExact
  )
import KelGroups.Client.Rules
  ( Config
  , Mutation(..)
  , Payload(..)
  , Roster(..)
  , State
  , ThresholdRule(..)
  , admit
  , advance
  , clockSkew
  , emptyState
  )
import KelGroups.Client.Locked (Recipe, copySize, recipe)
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
  , isDigest
  , kelEveryKey
  , kelEvents
  , kelHome
  , kelKeys
  , kelSn
  , kelTip
  )
import KelGroups.Client.Said (Answer(..), Said, contradicts, holds)
import KelGroups.Client.ServerKey (serverKey, serverKeyText)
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
  , locking :: Locking
  , prev :: Maybe Digest
  , time :: BigInt
  , digest :: Digest
  , sn :: Int
  }

-- | What an action carries for the members alone.
type Locking = { keyChange :: Maybe KeyChange, content :: Maybe String }

noLocking :: Locking
noLocking = { keyChange: Nothing, content: Nothing }

-- | Lean `Change`: a new key of the group, by its fingerprint, with a copy
-- | for each member in the order of the identifiers, and the key before.
type KeyChange =
  { recipe :: Recipe
  , print :: String
  , copies :: Array KeyCopy
  , back :: Maybe KeyBack
  }

-- | The key, locked for one member and the public key they sign with.
type KeyCopy = { member :: Prefix, with :: String, locked :: String }

-- | The key before, by the action that brought it, locked with the new one.
type KeyBack = { at :: Digest, locked :: String }

-- | Lean `Holder`: a member, and the key they sign with.
type Holder = { member :: Prefix, key :: String }

-- | A group as replayed from a refusal-free sync: its head, its chain
-- | (genesis first), its roster and the rest of its state as of the last
-- | action (parameters, open proposals, who is present), the validated KELs it
-- | came from, and for whom its key was last made, none when it has no key. `movedTo` is where the group went when the server it
-- | was read from no longer records anything of it; `waits` is the address
-- | a server that does not serve it yet waits for it at.
newtype GroupView = GroupView
  { group :: GroupId
  , head :: Digest
  , chain :: Array Action
  , roster :: Roster
  , state :: State
  , kels :: Map Prefix ValidatedKel
  , locked :: Maybe (Array Holder)
  , movedTo :: Maybe Address
  , waits :: Maybe Address
  }

derive instance eqGroupView :: Eq GroupView

instance showGroupView :: Show GroupView where
  show (GroupView v) =
    "GroupView " <> v.group <> " head=" <> v.head <> " " <> show v.roster

-- | What a view holds, read-only: a `GroupView` is built only by
-- | `replayGroup`.
viewRecord
  :: GroupView
  -> { group :: GroupId, head :: Digest, chain :: Array Action, roster :: Roster, state :: State, kels :: Map Prefix ValidatedKel, locked :: Maybe (Array Holder), movedTo :: Maybe Address, waits :: Maybe Address }
viewRecord (GroupView v) = v

-- | The view of a group that its server says has moved to this address. Its
-- | word is taken only when the history moves the group there.
closedFor :: String -> GroupView -> Maybe GroupView
closedFor to (GroupView v) = case v.state.place of
  Just a | addressText a == to -> Just (GroupView v { movedTo = Just a })
  _ -> Nothing

-- | The view of a group that its server says it waits for at this address:
-- | it serves it once more than half of the admins have said, to it, that the
-- | group comes there. None when what it says is no address.
waitedFor :: String -> GroupView -> Maybe GroupView
waitedFor at (GroupView v) = hush (address at) <#> \a -> GroupView v { waits = Just a }

-- | What a server's signed answer is worth beside the group it showed.
data Word
  -- | nothing signed, or not by the key it names, or about another group
  = Unsigned
  -- | signed by another key than the one the group accepts
  | OtherKey Said
  -- | signed by the accepted key, and the history shown denies it
  | Denied Said
  -- | signed by the accepted key, and so
  | Agreed Said

derive instance eqWord :: Eq Word

instance showWord :: Show Word where
  show = case _ of
    Unsigned -> "Unsigned"
    OtherKey s -> "OtherKey " <> show s
    Denied s -> "Denied " <> show s
    Agreed s -> "Agreed " <> show s

-- | Judge what came with a group. Keep what is `Agreed`: it is what a later
-- | answer is held against, with `wordOf` on a later view and with
-- | `KelGroups.Client.Said.clash`.
wordOf :: GroupView -> Maybe Said -> Word
wordOf (GroupView v) = case _ of
  Nothing -> Unsigned
  Just said -> case holds said of
    Just answer@(Last a)
      | a.group /= v.group -> Unsigned
      | said.key /= v.state.acceptedKey -> OtherKey said
      | contradicts v.group (map _.digest v.chain) answer -> Denied said
      | otherwise -> Agreed said
    _ -> Unsigned

-- | Who signs: an identifier and its Ed25519 secret key (tweetnacl form).
type Signer = { prefix :: Prefix, secretKey :: Uint8Array }

-- | The group action an interaction carries.
decodeAction :: SignedEvent -> Either String Action
decodeAction se = case se.event of
  Interaction d -> case d.anchors of
    [ held ] -> do
      { gid, payload, locking, prev, time } <- parseExact (anchorText held) >>= parseAnchor d.prefix
      pure
        { signer: d.prefix
        , gid
        , p: d.priorDigest
        , payload
        , locking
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
  -> Either String { gid :: GroupId, payload :: Payload, locking :: Locking, prev :: Maybe Digest, time :: BigInt }
parseAnchor founder json = do
  o <- object "group anchor" json
  payload <- field o "payload" >>= parsePayload
  time <- natural o "time"
  keyChange <- traverse parseChange (Object.lookup "key" o)
  content <- traverse (base64Of (const true)) (Object.lookup "locked" o)
  let
    locking = { keyChange, content }
    carried = [ "key" ] `onlyIf` isJust keyChange <> [ "locked" ] `onlyIf` isJust content
  case payload of
    Genesis _ _ -> do
      exactKeys "genesis anchor" ([ "payload", "time" ] <> carried) o
      pure { gid: founder, payload, locking, prev: Nothing, time }
    _ -> do
      -- the word that the group comes somewhere carries nothing beside it
      let
        beside = case payload of
          Come _ _ -> []
          _ -> carried
      exactKeys "group anchor" ([ "group", "prev", "payload", "time" ] <> beside) o
      gid <- field o "group" >>= string "group"
      prev <- field o "prev" >>= string "prev"
      pure { gid, payload, locking, prev: Just prev, time }
  where
  onlyIf xs yes = if yes then xs else []

parseChange :: Exact -> Either String KeyChange
parseChange json = do
  o <- object "key" json
  exactKeys "key" [ "recipe", "print", "copies", "back" ] o
  made <- field o "recipe" >>= named
  print <- field o "print" >>= base64Of (_ == 32)
  copies <- field o "copies" >>= exactArray >>> note "copies: not an array" >>= traverse (copy made)
  back <- field o "back" >>= \b -> if exactRaw b == "null" then pure Nothing else Just <$> before b
  let who = map _.member copies
  unless (all identity (Array.zipWith (<) who (Array.drop 1 who)))
    $ Left "copies: not in the order of the members, each once"
  pure { recipe: made, print, copies, back }
  where
  named j = do
    o <- object "recipe" j
    exactKeys "recipe" [ "name", "number" ] o
    name <- field o "name" >>= string "name"
    number <- natural o "number" >>= BigInt.toString >>> Int.fromString >>> note "number: too large"
    pure { name, number }
  -- A copy of another recipe is as long as that one makes it: it is read,
  -- so that the refusal can say what is wrong
  size made = if made == recipe then (_ == copySize) else const true
  copy made j = do
    o <- object "copy" j
    exactKeys "copy" [ "for", "with", "copy" ] o
    member <- field o "for" >>= string "for"
    with <- field o "with" >>= string "with"
    locked <- field o "copy" >>= base64Of (size made)
    pure { member, with, locked }
  before j = do
    o <- object "back" j
    exactKeys "back" [ "at", "key" ] o
    at <- field o "at" >>= string "at"
    locked <- field o "key" >>= base64Of (_ == 48)
    pure { at, locked }

-- | So many bytes in base64url without padding, in the one way there is to
-- | write them.
base64Of :: (Int -> Boolean) -> Exact -> Either String String
base64Of size json = do
  s <- string "base64url" json
  digits <- note wrong (traverse digit (CU.toCharArray s))
  let
    rest = CU.length s `mod` 4
    end = maybe 0 identity (Array.last digits)
    canonical = case rest of
      0 -> true
      2 -> end .&. 15 == 0
      3 -> end .&. 3 == 0
      _ -> false
  if canonical && size (CU.length s / 4 * 3 + max 0 (rest - 1)) then pure s
  else Left wrong
  where
  wrong = "not base64url of the right length"
  digit c = CU.indexOf (Pattern (CU.singleton c))
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"

parsePayload :: Exact -> Either String Payload
parsePayload json = do
  o <- object "payload" json
  t <- field o "t" >>= string "t"
  case t of
    "genesis" -> do
      exactKeys "genesis payload" [ "t", "config", "server" ] o
      Genesis <$> (field o "config" >>= parseConfig) <*> (field o "server" >>= string "server" >>= serverKey)
    "add" -> do
      exactKeys "add payload" [ "t", "member" ] o
      Add <$> (field o "member" >>= string "member")
    "propose" -> do
      exactKeys "propose payload" [ "t", "mutation" ] o
      Propose <$> (field o "mutation" >>= parseMutation)
    "approve" -> do
      exactKeys "approve payload" [ "t", "proposal" ] o
      Approve <$> (field o "proposal" >>= string "proposal")
    "withdraw" -> do
      exactKeys "withdraw payload" [ "t", "proposal" ] o
      Withdraw <$> (field o "proposal" >>= string "proposal")
    "leave" -> Leave <$ exactKeys "leave payload" [ "t" ] o
    "present" -> Present <$ exactKeys "present payload" [ "t" ] o
    "app" -> do
      exactKeys "app payload" [ "t", "data" ] o
      App <<< valueExact <$> field o "data"
    "come" -> do
      exactKeys "come payload" [ "t", "to", "key" ] o
      Come <$> (field o "to" >>= string "to" >>= address) <*> (field o "key" >>= string "key" >>= serverKey)
    "vouch" -> do
      exactKeys "vouch payload" [ "t", "at", "print" ] o
      Vouch <$> (field o "at" >>= digest) <*> (field o "print" >>= digest)
    other -> Left ("unknown payload " <> show other)
  where
  digest json = do
    d <- string "digest" json
    if isDigest d then Right d else Left ("not a digest: " <> show d)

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
      exactKeys "mutation" [ "t", "to", "key" ] o
      MoveTo <$> (field o "to" >>= string "to" >>= address) <*> (field o "key" >>= string "key" >>= serverKey)
    "accept" -> do
      exactKeys "mutation" [ "t", "key" ] o
      Accept <$> (field o "key" >>= string "key" >>= serverKey)
    other -> Left ("unknown mutation " <> show other)

parseConfig :: Exact -> Either String Config
parseConfig json = do
  o <- object "config" json
  let versioned = Object.member "rules" o
  exactKeys "config"
    ([ "silence", "wait", "threshold" ] <> if versioned then [ "rules" ] else [])
    o
  silence <- natural o "silence"
  wait <- natural o "wait"
  threshold <- field o "threshold" >>= parseRule
  rulesVersion <- if versioned then natural o "rules" else pure one
  when (versioned && rulesVersion < BigInt.fromInt 2)
    $ Left "rules: the first version is left out"
  pure { silence, wait, threshold, rulesVersion }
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
encodeAnchor :: GroupId -> Digest -> BigInt -> Payload -> Locking -> Json
encodeAnchor g h time payload locking = anchor case payload of
  Genesis _ _ -> obj $ carried <>
    [ Tuple "payload" (payloadJson payload)
    , Tuple "time" (whole time)
    ]
  _ -> obj $ carried <>
    [ Tuple "group" (fromString g)
    , Tuple "payload" (payloadJson payload)
    , Tuple "prev" (fromString h)
    , Tuple "time" (whole time)
    ]

  where
  carried = given "key" changeJson locking.keyChange <> given "locked" fromString locking.content

  given :: forall a. String -> (a -> Json) -> Maybe a -> Array (Tuple String Json)
  given k f = maybe [] \x -> [ Tuple k (f x) ]

  changeJson c = obj
    [ Tuple "back" (maybe jsonNull backJson c.back)
    , Tuple "copies" (fromArray (map copyJson c.copies))
    , Tuple "print" (fromString c.print)
    , Tuple "recipe" $ obj
        [ Tuple "name" (fromString c.recipe.name)
        , Tuple "number" (fromNumber (Int.toNumber c.recipe.number))
        ]
    ]
  copyJson c = obj
    [ Tuple "copy" (fromString c.locked)
    , Tuple "for" (fromString c.member)
    , Tuple "with" (fromString c.with)
    ]
  backJson b = obj [ Tuple "at" (fromString b.at), Tuple "key" (fromString b.locked) ]

-- | A whole number of any size among JavaScript values: only `canonical`
-- | reads it.
foreign import whole :: BigInt -> Json

payloadJson :: Payload -> Json
payloadJson = case _ of
  Genesis c k -> obj [ Tuple "config" (configJson c), Tuple "server" (fromString (serverKeyText k)), tag "genesis" ]
  Add x -> obj [ Tuple "member" (fromString x), tag "add" ]
  Propose m -> obj [ Tuple "mutation" (mutationJson m), tag "propose" ]
  Approve i -> obj [ Tuple "proposal" (fromString i), tag "approve" ]
  Withdraw i -> obj [ Tuple "proposal" (fromString i), tag "withdraw" ]
  Leave -> obj [ tag "leave" ]
  Present -> obj [ tag "present" ]
  App d -> obj [ Tuple "data" d, tag "app" ]
  Come a k -> obj [ Tuple "key" (fromString (serverKeyText k)), tag "come", Tuple "to" (fromString (addressText a)) ]
  Vouch d n -> obj [ Tuple "at" (fromString d), Tuple "print" (fromString n), tag "vouch" ]

mutationJson :: Mutation -> Json
mutationJson = case _ of
  Remove x -> member "remove" x
  Grant x -> member "grant" x
  Revoke x -> member "revoke" x
  Elect x -> member "elect" x
  Configure c -> obj [ Tuple "config" (configJson c), tag "configure" ]
  MoveTo a k -> obj [ Tuple "key" (fromString (serverKeyText k)), tag "move", Tuple "to" (fromString (addressText a)) ]
  Accept k -> obj [ Tuple "key" (fromString (serverKeyText k)), tag "accept" ]
  where
  member t x = obj [ Tuple "member" (fromString x), tag t ]

configJson :: Config -> Json
configJson c = obj $ versioned <>
  [ Tuple "silence" (whole c.silence)
  , Tuple "threshold" (ruleJson c.threshold)
  , Tuple "wait" (whole c.wait)
  ]
  where
  versioned
    | c.rulesVersion == one = []
    | otherwise = [ Tuple "rules" (whole c.rulesVersion) ]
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
  { s: state, made } <- fold line
  pure $ GroupView
    { group: g
    , head: maybe' h (map _.digest (Array.last line))
    , chain: line
    , roster: state.roster
    , state
    , kels
    , locked: made
    , movedTo: Nothing
    , waits: Nothing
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
    | otherwise = tailRec go { s: emptyState, made: Nothing, i: 0 }
        where
        go { s, made, i } = case Array.index line i of
          Nothing -> Done (Right { s, made })
          Just a -> case stepped s made a of
            Left cls -> Done (Left (RuleViolation { digest: a.digest, class: cls }))
            Right next -> Loop { s: next.s, made: next.made, i: i + 1 }

  stepped s made a = do
    s' <- admit clockSkew home g s (moveOf a)
    made' <- case a.payload of
      Genesis _ _ -> keyKept kels a ([] <$ a.locking.keyChange) [ a.signer ]
      Add x -> keyKept kels a made (membersAt a s <> [ x ])
      -- a coming changes neither the members nor the group's key
      Come _ _ -> pure made
      _ -> keyKept kels a made (membersAt a s)
    pure { s: s', made: made' }

  membersAt a s = case (advance a.time s).roster of
    Roster r -> r.members

  moveOf a = { id: a.digest, signer: a.signer, time: a.time, payload: a.payload }

-- | Lean `Locked.takes`, as who replays checks it: for whom the group's key
-- | is made after this action, given for whom it was before and who should
-- | read the action. The key a copy is for has to have been its member's
-- | once: when it was replaced is not on the group's line.
keyKept
  :: Map Prefix ValidatedKel
  -> Action
  -> Maybe (Array Holder)
  -> Array Prefix
  -> Either String (Maybe (Array Holder))
keyKept kels a before readers = case before of
  Nothing -> do
    unless (isNothing a.locking.keyChange && isNothing a.locking.content) $ Left "notLocked"
    pure Nothing
  Just old -> do
    case a.payload of
      App _ -> Left "inClear"
      _ -> pure unit
    case a.locking.keyChange of
      Nothing -> do
        unless (fits old) $ Left "keyNeeded"
        pure (Just old)
      Just c -> do
        -- There is one recipe yet, so its number cannot go back
        unless (c.recipe == recipe) $ Left "unknownRecipe"
        let new = map (\x -> { member: x.member, key: x.with }) c.copies
        unless (fits new) $ Left "keyNotForThem"
        pure (Just new)
  where
  fits hs = map _.member hs == Set.toUnfoldable (Set.fromFoldable readers) && all theirs hs
  theirs h = maybe false (Array.elem h.key <<< kelEveryKey) (Map.lookup h.member kels)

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
signAction s now v payload = signLocked s now v payload noLocking

-- | The same with what the members alone read, made for this view.
signLocked
  :: Signer -> BigInt -> GroupView -> Payload -> Locking -> Either SyncRefusal SignedEvent
signLocked s now (GroupView v) payload locking = do
  let notSigner = NotSigner { prefix: s.prefix }
  kel <- note notSigner (Map.lookup s.prefix v.kels)
  let key = Cesr.encode { code: Ed25519PubKey, raw: U8.slice 32 64 s.secretKey }
  index <- note notSigner (Array.elemIndex key (kelKeys kel))
  let
    event = interaction
      { prefix: s.prefix
      , sequenceNumber: kelSn kel + 1
      , priorDigest: kelTip kel
      , anchors: [ encodeAnchor v.group v.head (max now v.state.lastTime) payload locking ]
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
