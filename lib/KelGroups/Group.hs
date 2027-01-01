{-# LANGUAGE DuplicateRecordFields #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE TupleSections #-}

{- |
Module      : KelGroups.Group
Description : A group that never stalls, and the admission of actions
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

A group action is an interaction event in the signer's hosted member
KEL whose @a@ holds exactly one group anchor. The group chain is
nothing but the @prev@ links between those anchors. This module is
pure and speaks the words of the Lean model (@KelGroups.Sovereign@).

A group is computed only when an action is recorded. The action's time
first runs the group forward through every instant at which someone
went silent or a deadline fell, in order ('advance'); then the signer
is present and the action has its effect; then every open proposal is
judged ('step'). Every change is reported, in order, as a
'Happening'.

The anchor is a JSON object with exactly these keys:

> {"time": <seconds>, "payload": {"t": "genesis", "config": <config>, "server": <key>}}
> {"time": .., "group": <id>, "prev": <digest>, "payload": <payload>}

a @\<config\>@ is

> {"silence": n, "wait": n, "threshold": {"t": "atLeast", "num": n, "den": n}}

with @"moreThan"@ the other threshold rule, and a non-genesis payload
is one of

> {"t": "add", "member": <prefix>}
> {"t": "propose", "mutation": <mutation>}
> {"t": "approve", "proposal": <digest>}
> {"t": "withdraw", "proposal": <digest>}
> {"t": "leave"}
> {"t": "present"}
> {"t": "app", "data": <any>}
> {"t": "vouch", "at": <digest>, "print": <digest>}

where a mutation is one of

> {"t": "remove" | "grant" | "revoke" | "elect", "member": <prefix>}
> {"t": "configure", "config": <config>}
> {"t": "move", "to": <address>, "key": <key>}
> {"t": "accept", "key": <key>}

and a @\<key\>@ is that of the server ("KelGroups.ServerKey").
A genesis names no group: its group id is its signer's identifier, whose
inception says that it founds one. The signer is the sole member and admin.
-}
module KelGroups.Group
    ( -- * Settings
      ThresholdRule (..)
    , thresholdCount
    , thresholdOf
    , thresholdValid
    , Config (..)
    , configValid
    , clockSkew

      -- * Actions
    , Mutation (..)
    , Payload (..)
    , Coming (..)
    , Action (..)
    , decodeAction
    , decodePayload
    , encodePayload
    , parseMutation
    , encodeMutation
    , parseConfig
    , encodeConfig
    , actionAnchor
    , actionDigest
    , KeyChange (..)
    , KeyCopy (..)
    , KeyBack (..)
    , Locking (..)
    , noLocking

      -- * Groups
    , Roster (..)
    , Proposal (..)
    , Group (..)
    , emptyGroup
    , viewOf
    , presentAdmins
    , presentMembers
    , silentMembers
    , electorate
    , mayApprove
    , awaited
    , majority
    , guardOk

      -- * One action
    , Move (..)
    , moveOf
    , Stepped (..)
    , step
    , advance
    , fresh
    , membershipOk
    , groupOk

      -- * Chains
    , Chain
    , chainActions
    , chainGroup
    , chainPeople
    , peopleOf
    , chainId
    , chainLocked
    , Holder
    , holdersOf
    , head
    , roster

      -- * Checkpoints
    , Checkpoint (..)
    , KeyThen (..)
    , chainCheckpoint
    , chainCount
    , fromCheckpoint
    , restingChain
    , Vouching (..)
    , vouching
    , cutAt

      -- * Group index
    , GroupIndex (..)
    , groupIndex

      -- * Admission
    , Hosted (..)
    , Admission (..)
    , Admitted (..)
    , GroupRefusal (..)
    , admit
    , asksForRules
    , retried
    , retriedAs
    , movedAway
    , whereItWent
    , chainFrom
    , goingOn
    , rebuildChains
    ) where

import Control.Monad (foldM, guard, unless, when, (>=>))
import Data.Aeson
    ( Object
    , Value
    , object
    , withObject
    , (.!=)
    , (.:)
    , (.:?)
    , (.=)
    )
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (Pair, Parser, parseEither)
import Data.Bifunctor (first)
import Data.Foldable (find, foldl', toList)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe
    ( fromMaybe
    , isJust
    , isNothing
    , listToMaybe
    , mapMaybe
    , maybeToList
    )
import Data.Sequence (Seq, ViewR (..), viewr, (|>))
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import KelGroups.Address (Address, address, addressText)
import KelGroups.App
    ( AppRefusal
    , Change (..)
    , Happening (..)
    )
import KelGroups.GroupView (GroupView, groupView)
import KelGroups.Kel
    ( KelRefusal (..)
    , MemberKel
    , Standing (..)
    , appendInteraction
    , canonical
    , currentKeys
    , everyKey
    , kelEvents
    , kelHome
    , ofNewerKind
    , serverKeysIn
    )
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Codec (base64Of, exactKeys)
import KelGroups.Locked (Recipe (..), copySize, recipe)
import KelGroups.ServerKey
    ( ServerKey
    , noServerKey
    , serverKey
    , serverKeyText
    )
import KelGroups.Vote.Types (Threshold)
import Keri.Cesr.DerivationCode (DerivationCode (Blake2bDigest))
import Keri.Event
    ( Event (..)
    , InteractionData (..)
    , eventDigest
    , eventPrefix
    , eventSequenceNumber
    , eventType
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))
import Numeric.Natural (Natural)
import Prelude hiding (head)

-- --------------------------------------------------------
-- Settings
-- --------------------------------------------------------

-- | How many of @n@ voters an application question needs.
data ThresholdRule
    = -- | @num/den@ of the voters, rounded up
      AtLeast Natural Natural
    | -- | @num/den@ of the voters rounded down, plus one
      MoreThan Natural Natural
    deriving stock (Show, Eq)

-- | The approvals the rule asks for among @n@ voters.
thresholdCount :: ThresholdRule -> Natural -> Natural
thresholdCount rule n = case rule of
    AtLeast num den
        | den == 0 -> 0
        | otherwise -> (n * num + den - 1) `div` den
    MoreThan num den
        | den == 0 -> 1
        | otherwise -> n * num `div` den + 1

-- | The rule as the vote machine reads it.
thresholdOf :: ThresholdRule -> Threshold
thresholdOf = thresholdCount

{- | A rule is valid when its denominator is positive and it asks for
between 1 and @n@ approvals for every positive @n@.
-}
thresholdValid :: ThresholdRule -> Bool
thresholdValid = \case
    AtLeast num den -> 0 < num && num <= den
    MoreThan num den -> num < den

{- | The parameters of a group, chosen at creation and changed by
vote. Times are in seconds. There is no default.
-}
data Config = Config
    { silence :: Integer
    -- ^ A signer is present this long after their last action
    , wait :: Integer
    -- ^ How long a decision that depends on silence waits
    , threshold :: ThresholdRule
    -- ^ The threshold of application questions
    , rulesVersion :: Natural
    -- ^ The version of the application's rules, for the members' programs
    }
    deriving stock (Show, Eq)

{- | Both periods exceed the clock skew the server allows, and the
threshold is valid.
-}
configValid :: Integer -> Config -> Bool
configValid skew Config{silence, wait, threshold} =
    silence > skew && wait > skew && thresholdValid threshold

{- | The seconds an action's signed time may be behind the server's
clock. Every party that replays a chain uses the same value, since a
deadline is @time + skew + wait@.
-}
clockSkew :: Integer
clockSkew = 300

-- --------------------------------------------------------
-- Actions
-- --------------------------------------------------------

-- | A change that has to be voted.
data Mutation
    = -- | Make an identity neither member nor admin
      Remove Text
    | -- | Make a member an admin
      Grant Text
    | -- | Make an admin a plain member
      Revoke Text
    | -- | Change the group's parameters
      Configure Config
    | -- | Members make one of them an admin while none is present
      Elect Text
    | -- | Move the group to the server at this address, that signs with this key
      MoveTo Address ServerKey
    | -- | From now on this is the key of the server
      Accept ServerKey
    deriving stock (Show, Eq)

-- | Lean @Payload@.
data Payload
    = -- | Create a group with these parameters, on the server with this key
      Genesis Config ServerKey
    | -- | Make an identity a member
      Add Text
    | -- | Open a proposal; its id is this action's digest
      Propose Mutation
    | -- | Approve the open proposal with this id
      Approve Text
    | {- | Take back the open proposal with this id: its proposer's alone to
      sign
      -}
      Withdraw Text
    | -- | The signer leaves the group
      Leave
    | -- | A sign of presence, nothing else
      Present
    | -- | Application data, opaque to the core
      App Value
    | {- | The signer's word that the group comes to this address, with a
      server that signs with this key. No proposal and no vote: the group is
      there once more than half of all the admins have said it
      -}
      Come Address ServerKey
    | {- | The signer has made the checkpoint of the action with this digest
      from the history, and it has this print
      -}
      Vouch Text Text
    deriving stock (Show, Eq)

-- | One admin's word on where the group comes.
data Coming = Coming
    { comer :: Text
    , comeTo :: Address
    , comeKey :: ServerKey
    }
    deriving stock (Show, Eq)

-- | Lean @Action@, with the signed event it was decoded from.
data Action = Action
    { signer :: Text
    -- ^ The event's @i@
    , gid :: Text
    -- ^ The anchor's group, or the signer at genesis
    , p :: Text
    -- ^ The event's @p@: the signer's KEL tip it extends
    , payload :: Payload
    , prev :: Maybe Text
    -- ^ The group head it extends; none at genesis
    , time :: Integer
    -- ^ When it was signed, in seconds
    , locking :: Locking
    -- ^ What it has locked, and the new key it brings
    , signed :: SignedEvent
    }
    deriving stock (Show, Eq)

{- | What an action carries for the members alone. The server opens none of
it, and asks only that a new key is there when it has to be.
-}
data Locking = Locking
    { keyChange :: Maybe KeyChange
    , content :: Maybe Text
    -- ^ In base64url
    }
    deriving stock (Show, Eq)

noLocking :: Locking
noLocking = Locking Nothing Nothing

-- | Lean @Change@: a new key of the group.
data KeyChange = KeyChange
    { keyRecipe :: Recipe
    -- ^ By which its copies are made
    , keyPrint :: Text
    -- ^ By which it is recognised
    , keyCopies :: [KeyCopy]
    -- ^ In the order of the identifiers
    , keyBack :: Maybe KeyBack
    }
    deriving stock (Show, Eq)

-- | The key, locked for one member.
data KeyCopy = KeyCopy
    { copyMember :: Text
    , copyWith :: Text
    -- ^ The public key the member signs with
    , copyLocked :: Text
    }
    deriving stock (Show, Eq)

-- | The key before, locked with the new one.
data KeyBack = KeyBack
    { backAt :: Text
    -- ^ The digest of the action that brought the key before
    , backLocked :: Text
    }
    deriving stock (Show, Eq)

-- | The group action an interaction carries.
decodeAction :: SignedEvent -> Either GroupRefusal Action
decodeAction se@SignedEvent{event} = case event of
    Interaction InteractionData{prefix, priorDigest, anchors} ->
        case anchors of
            [anchor] -> do
                when (any ofNewerKind (serverKeysIn anchor)) $
                    Left (KelRefused NewerKind)
                (g, pl, h, t, locking) <-
                    first (NotAGroupAction . T.pack) $
                        parseEither (parseAnchor prefix) anchor
                pure
                    Action
                        { signer = prefix
                        , gid = g
                        , p = priorDigest
                        , payload = pl
                        , prev = h
                        , time = t
                        , locking
                        , signed = se
                        }
            _ -> Left (NotAGroupAction "a must hold exactly one anchor")
    other -> Left (KelRefused (UnexpectedEventKind (eventType other)))

-- | Group id, payload, @prev@ and time of an anchor.
parseAnchor
    :: Text
    -> Value
    -> Parser (Text, Payload, Maybe Text, Integer, Locking)
parseAnchor founder = withObject "group anchor" $ \o -> do
    unless (KeyMap.member "time" o) $
        fail
            "group anchor without a time: recorded before actions \
            \carried one, and not migrated"
    pl <- o .: "payload" >>= parsePayload
    t <- natural "time" o
    keyChange <- traverse parseChange (KeyMap.lookup "key" o)
    content <- traverse (base64Of (const True)) (KeyMap.lookup "locked" o)
    let locking = Locking{keyChange, content}
        carried =
            ["key" | isJust keyChange] <> ["locked" | isJust content]
    case pl of
        Genesis{} -> do
            exactKeys "genesis anchor" (["payload", "time"] <> carried) o
            pure (founder, pl, Nothing, t, locking)
        _ -> do
            -- the word that the group comes somewhere carries no key
            exactKeys
                "group anchor"
                ( ["group", "prev", "payload", "time"]
                    <> case pl of
                        Come{} -> []
                        _ -> carried
                )
                o
            g <- o .: "group"
            h <- o .: "prev"
            pure (g, pl, Just h, t, locking)

parseChange :: Value -> Parser KeyChange
parseChange = withObject "key" $ \o -> do
    exactKeys "key" ["recipe", "print", "copies", "back"] o
    keyRecipe <- o .: "recipe" >>= named
    keyPrint <- o .: "print" >>= base64Of (== 32)
    keyCopies <- o .: "copies" >>= traverse (copy keyRecipe)
    keyBack <- o .: "back" >>= traverse back
    let who = map copyMember keyCopies
    unless (and (zipWith (<) who (drop 1 who))) $
        fail "copies: not in the order of the members, each once"
    pure KeyChange{keyRecipe, keyPrint, keyCopies, keyBack}
  where
    named = withObject "recipe" $ \o -> do
        exactKeys "recipe" ["name", "number"] o
        Recipe <$> o .: "name" <*> o .: "number"
    -- A copy of another recipe is as long as that one makes it: it is read,
    -- so that the refusal can say what is wrong
    size made
        | made == recipe = (== copySize)
        | otherwise = const True
    copy made = withObject "copy" $ \o -> do
        exactKeys "copy" ["for", "with", "copy"] o
        KeyCopy
            <$> o .: "for"
            <*> o .: "with"
            <*> (o .: "copy" >>= base64Of (size made))
    back = withObject "back" $ \o -> do
        exactKeys "back" ["at", "key"] o
        KeyBack <$> o .: "at" <*> (o .: "key" >>= base64Of (== 48))

encodeLocking :: Locking -> [Pair]
encodeLocking Locking{keyChange, content} =
    foldMap (\c -> ["key" .= change c]) keyChange
        <> foldMap (\c -> ["locked" .= c]) content
  where
    change KeyChange{keyRecipe, keyPrint, keyCopies, keyBack} =
        object
            [ "recipe" .= name keyRecipe
            , "print" .= keyPrint
            , "copies" .= map copy keyCopies
            , "back" .= fmap back keyBack
            ]
    name Recipe{recipeName, recipeNumber} =
        object ["name" .= recipeName, "number" .= recipeNumber]
    copy KeyCopy{copyMember, copyWith, copyLocked} =
        object
            ["for" .= copyMember, "with" .= copyWith, "copy" .= copyLocked]
    back KeyBack{backAt, backLocked} =
        object ["at" .= backAt, "key" .= backLocked]

natural :: String -> Object -> Parser Integer
natural k o = do
    n <- case k of
        "time" -> o .: "time"
        "silence" -> o .: "silence"
        "wait" -> o .: "wait"
        "num" -> o .: "num"
        _ -> o .: "den"
    when (n < 0) $ fail (k <> ": negative")
    pure n

-- | A payload from its wire form.
decodePayload :: Value -> Either String Payload
decodePayload = parseEither parsePayload

parsePayload :: Value -> Parser Payload
parsePayload = withObject "payload" $ \o -> do
    t <- o .: "t"
    case t :: Text of
        "genesis" -> do
            exactKeys "genesis payload" ["t", "config", "server"] o
            Genesis
                <$> (o .: "config" >>= parseConfig)
                <*> (o .: "server" >>= parseKey)
        "add" -> do
            exactKeys "add payload" ["t", "member"] o
            Add <$> o .: "member"
        "propose" -> do
            exactKeys "propose payload" ["t", "mutation"] o
            Propose <$> (o .: "mutation" >>= parseMutation)
        "approve" -> do
            exactKeys "approve payload" ["t", "proposal"] o
            Approve <$> o .: "proposal"
        "withdraw" -> do
            exactKeys "withdraw payload" ["t", "proposal"] o
            Withdraw <$> o .: "proposal"
        "leave" -> Leave <$ exactKeys "leave payload" ["t"] o
        "present" -> Present <$ exactKeys "present payload" ["t"] o
        "app" -> do
            exactKeys "app payload" ["t", "data"] o
            App <$> o .: "data"
        "come" -> do
            exactKeys "come payload" ["t", "to", "key"] o
            to <- o .: "to"
            Come
                <$> either (fail . T.unpack . ("to: " <>)) pure (address to)
                <*> (o .: "key" >>= parseKey)
        "vouch" -> do
            exactKeys "vouch payload" ["t", "at", "print"] o
            Vouch <$> (o .: "at" >>= digest) <*> (o .: "print" >>= digest)
        other -> fail ("unknown payload " <> show other)
  where
    digest d
        | isJust (canonical Blake2bDigest d) = pure d
        | otherwise = fail "vouch: not a digest"

parseMutation :: Value -> Parser Mutation
parseMutation = withObject "mutation" $ \o -> do
    t <- o .: "t"
    let member k = do
            exactKeys "mutation" ["t", "member"] o
            k <$> o .: "member"
    case t :: Text of
        "remove" -> member Remove
        "grant" -> member Grant
        "revoke" -> member Revoke
        "elect" -> member Elect
        "configure" -> do
            exactKeys "mutation" ["t", "config"] o
            Configure <$> (o .: "config" >>= parseConfig)
        "move" -> do
            exactKeys "mutation" ["t", "to", "key"] o
            to <- o .: "to"
            MoveTo
                <$> either (fail . T.unpack . ("to: " <>)) pure (address to)
                <*> (o .: "key" >>= parseKey)
        "accept" -> do
            exactKeys "mutation" ["t", "key"] o
            Accept <$> (o .: "key" >>= parseKey)
        other -> fail ("unknown mutation " <> show other)

parseKey :: Text -> Parser ServerKey
parseKey = either (fail . T.unpack) pure . serverKey

parseConfig :: Value -> Parser Config
parseConfig = withObject "config" $ \o -> do
    exactKeys
        "config"
        ( ["silence", "wait", "threshold"]
            <> ["rules" | KeyMap.member "rules" o]
        )
        o
    s <- natural "silence" o
    w <- natural "wait" o
    r <- o .: "threshold" >>= parseRule
    -- The first version is left out
    n <- o .:? "rules" .!= 1
    when (KeyMap.member "rules" o && n < 2) $
        fail "rules: the first version is left out"
    pure Config{silence = s, wait = w, threshold = r, rulesVersion = n}
  where
    parseRule = withObject "threshold" $ \o -> do
        exactKeys "threshold" ["t", "num", "den"] o
        t <- o .: "t"
        num <- fromInteger <$> natural "num" o
        den <- fromInteger <$> natural "den" o
        case t :: Text of
            "atLeast" -> pure (AtLeast num den)
            "moreThan" -> pure (MoreThan num den)
            other -> fail ("unknown threshold " <> show other)

-- | The wire form of a payload, the inverse of the parser.
encodePayload :: Payload -> Value
encodePayload = \case
    Genesis c k ->
        tagged
            "genesis"
            ["config" .= encodeConfig c, "server" .= serverKeyText k]
    Add x -> tagged "add" ["member" .= x]
    Propose m -> tagged "propose" ["mutation" .= encodeMutation m]
    Approve i -> tagged "approve" ["proposal" .= i]
    Withdraw i -> tagged "withdraw" ["proposal" .= i]
    Leave -> tagged "leave" []
    Present -> tagged "present" []
    App d -> tagged "app" ["data" .= d]
    Come a k ->
        tagged "come" ["to" .= addressText a, "key" .= serverKeyText k]
    Vouch d n -> tagged "vouch" ["at" .= d, "print" .= n]

tagged :: Text -> [Pair] -> Value
tagged t rest = object (("t" .= t) : rest)

-- | The wire form of a mutation.
encodeMutation :: Mutation -> Value
encodeMutation = \case
    Remove x -> tagged "remove" ["member" .= x]
    Grant x -> tagged "grant" ["member" .= x]
    Revoke x -> tagged "revoke" ["member" .= x]
    Elect x -> tagged "elect" ["member" .= x]
    Configure c -> tagged "configure" ["config" .= encodeConfig c]
    MoveTo a k ->
        tagged "move" ["to" .= addressText a, "key" .= serverKeyText k]
    Accept k -> tagged "accept" ["key" .= serverKeyText k]

-- | The wire form of the settings of a group.
encodeConfig :: Config -> Value
encodeConfig Config{silence, wait, threshold, rulesVersion} =
    object $
        [ "silence" .= silence
        , "wait" .= wait
        , "threshold" .= rule' threshold
        ]
            <> ["rules" .= rulesVersion | rulesVersion /= 1]
  where
    rule' = \case
        AtLeast n d -> tagged "atLeast" ["num" .= n, "den" .= d]
        MoreThan n d -> tagged "moreThan" ["num" .= n, "den" .= d]

{- | The anchor of an action signed at @t@: of a genesis when no group
id and head are given, else of an action extending that head.
-}
actionAnchor
    :: Integer -> Maybe (Text, Text) -> Payload -> Locking -> Value
actionAnchor t at pl locking =
    object $
        ["time" .= t, "payload" .= encodePayload pl]
            <> maybe [] (\(g, h) -> ["group" .= g, "prev" .= h]) at
            <> encodeLocking locking

-- | The @d@ of the action's event.
actionDigest :: Action -> Text
actionDigest = eventDigest . event . signed

-- --------------------------------------------------------
-- Groups
-- --------------------------------------------------------

-- | Members and admins of a group.
data Roster = Roster
    { members :: [Text]
    , admins :: [Text]
    }
    deriving stock (Show, Eq)

-- | A change waiting for approvals.
data Proposal = Proposal
    { proposalId :: Text
    , proposer :: Text
    , mutation :: Mutation
    , approvals :: [Text]
    , due :: Maybe Integer
    -- ^ The instant it takes effect if nothing stops it
    }
    deriving stock (Show, Eq)

-- | The replayed state of a group.
data Group = Group
    { groupRoster :: Roster
    , seen :: Map Text Integer
    -- ^ Time of each identity's last sign of presence
    , here :: Set Text
    -- ^ Who is present; the silent stay silent until they act
    , config :: Config
    , proposals :: [Proposal]
    -- ^ Open proposals, oldest first
    , lastTime :: Integer
    -- ^ Time of the last recorded action
    , acceptedKey :: ServerKey
    -- ^ The key the group takes its server's answers with
    , place :: Maybe Address
    -- ^ Where the admins last moved the group
    , coming :: [Coming]
    {- ^ Who has said that the group comes where, since the last action that
    was anything else
    -}
    }
    deriving stock (Show, Eq)

{- | The state before a genesis. Its parameters are placeholders: no
action but a genesis is admitted on it, and a genesis brings its own.
-}
emptyGroup :: Group
emptyGroup =
    Group
        { groupRoster = Roster [] []
        , seen = Map.empty
        , here = Set.empty
        , config = Config 0 0 (AtLeast 0 0) 0
        , proposals = []
        , lastTime = 0
        , place = Nothing
        , acceptedKey = noServerKey
        , coming = []
        }

groupMembers, groupAdmins :: Group -> [Text]
groupMembers = members . groupRoster
groupAdmins = admins . groupRoster

-- | The admins present, in roster order.
presentAdmins :: Group -> [Text]
presentAdmins g = filter (`Set.member` here g) (groupAdmins g)

-- | The members present, in roster order.
presentMembers :: Group -> [Text]
presentMembers g = filter (`Set.member` here g) (groupMembers g)

-- | The members who went silent, in roster order.
silentMembers :: Group -> [Text]
silentMembers g =
    filter (`Set.notMember` here g) (groupMembers g)

-- | What the group shows its application.
viewOf :: Group -> GroupView
viewOf g =
    groupView (groupMembers g) (groupAdmins g) (presentMembers g)

see :: Text -> Integer -> Group -> Group
see x t g =
    g{seen = Map.insert x t (seen g), here = Set.insert x (here g)}

happening :: Change -> Group -> Group -> Happening
happening c g g' =
    Happening
        c
        (viewOf g)
        (viewOf g')
        (thresholdOf (ruleOf (config g')))
  where
    ruleOf Config{threshold} = threshold

-- --------------------------------------------------------
-- Majorities
-- --------------------------------------------------------

-- | The approvals a majority of @n@ admins needs.
majority :: Int -> Int
majority n = (n + 1) `div` 2

{- | Approvals of @q@ among the voters. The proposer's own counts only
when @own@ holds.
-}
counted :: [Text] -> Proposal -> Bool -> Int
counted voters q own =
    length
        [ x
        | x <- voters
        , x `elem` approvals q
        , x /= proposer q || own
        ]

isElect :: Mutation -> Bool
isElect = \case
    Elect _ -> True
    _ -> False

{- | Those of the voters who have a say on a change. With three or
more admins, the admin a removal or a revocation is about has none.
-}
withSay :: Group -> Mutation -> [Text] -> [Text]
withSay g change' voters = case change' of
    Remove x -> others x
    Revoke x -> others x
    _ -> voters
  where
    others x
        | length (groupAdmins g) >= 3 = filter (/= x) voters
        | otherwise = voters

{- | Present admins approve it by a majority of all admins, both
counted among those with a say. An election never passes this way.
-}
passesFull :: Group -> Proposal -> Bool
passesFull g q =
    not (isElect (mutation q))
        && not (null voters)
        && majority (length voters)
            <= counted present q (all (== proposer q) as)
  where
    as = groupAdmins g
    voters = withSay g (mutation q) as
    present = withSay g (mutation q) (presentAdmins g)

{- | A majority of a non-empty set of voters. The proposer's own
approval counts only when @own@ holds.
-}
reaches :: [Text] -> Bool -> Proposal -> Bool
reaches voters own q =
    not (null voters)
        && majority (length voters) <= counted voters q own

{- | Passes among those present: the admins with a say, or, for an
election, the members while no admin is present. The proposer approves
alone only when nobody else is present, the admin concerned included.
-}
passesPresent :: Group -> Proposal -> Bool
passesPresent g q
    | isElect (mutation q) =
        null admins' && reaches members' (ownOnly members') q
    | otherwise =
        reaches (withSay g (mutation q) admins') (ownOnly admins') q
  where
    admins' = presentAdmins g
    members' = presentMembers g
    ownOnly = all (== proposer q)

{- | Whose approval can count for a proposal, silent or not: the admins
with a say, or, for an election, the members.
-}
electorate :: Group -> Proposal -> [Text]
electorate g q
    | isElect (mutation q) = groupMembers g
    | otherwise = withSay g (mutation q) (groupAdmins g)

{- | Whether an approval signed by them now is admitted and counted. Who
signs is present, so a silent one may, and an admin who comes back ends an
election.
-}
mayApprove :: Text -> Group -> Proposal -> Bool
mayApprove x g q =
    x `elem` electorate g q
        && x `notElem` approvals q
        && (x /= proposer q || voters == [x])
        && not (isElect (mutation q) && not (null (presentAdmins g')))
  where
    g' = g{here = Set.insert x (here g)}
    voters
        | isElect (mutation q) = presentMembers g'
        | otherwise = presentAdmins g'

-- | Those present whose approval a proposal can still get.
awaited :: Group -> Proposal -> [Text]
awaited g q =
    [x | x <- presentMembers g, mayApprove x g q]

-- --------------------------------------------------------
-- Changes
-- --------------------------------------------------------

-- | The roster has no members, or has an admin.
guardOk :: Roster -> Bool
guardOk r = null (members r) || not (null (admins r))

without :: Text -> Roster -> Roster
without x r =
    Roster (filter (/= x) (members r)) (filter (/= x) (admins r))

addAdmin :: Text -> Roster -> Roster
addAdmin x r = r{admins = x : admins r}

applyMutation :: Integer -> Mutation -> Group -> Group
applyMutation t m g = case m of
    Remove x -> g{groupRoster = without x (groupRoster g)}
    Grant x -> promote x
    Revoke x ->
        g
            { groupRoster =
                (groupRoster g)
                    { admins = filter (/= x) (groupAdmins g)
                    }
            }
    Configure c -> g{config = c}
    MoveTo a k -> g{place = Just a, acceptedKey = k}
    Accept k -> g{acceptedKey = k}
    Elect x -> promote x
  where
    promote x =
        see x t g{groupRoster = addAdmin x (groupRoster g)}

mutationChange :: Mutation -> Change
mutationChange = \case
    Remove x -> Removed x
    Grant x -> Granted x
    Revoke x -> Revoked x
    Configure _ -> Configured
    MoveTo _ _ -> Configured
    Accept _ -> Configured
    Elect x -> Granted x

{- | Whether the change makes sense on the group: checked when it is
proposed and again when it takes effect.
-}
validAt :: Group -> Mutation -> Either GroupRefusal ()
validAt g m = do
    case m of
        Remove x -> member x
        Grant x -> member x >> notAdmin x
        Revoke x ->
            unless (x `elem` groupAdmins g) $ Left TargetNotAdmin
        Configure c -> when (rulesVersion c < rulesVersion (config g)) $ Left OlderRules
        MoveTo a _ -> when (place g == Just a) $ Left AlreadyThere
        Accept k -> when (acceptedKey g == k) $ Left AlreadyAccepted
        Elect x -> do
            member x
            notAdmin x
            unless (x `Set.member` here g) $ Left CandidateSilent
            unless (null (presentAdmins g)) $ Left AdminPresent
    unless (guardOk (groupRoster (applyMutation 0 m g))) $
        Left LastAdmin
  where
    member x =
        unless (x `elem` groupMembers g) $ Left TargetNotMember
    notAdmin x =
        when (x `elem` groupAdmins g) $ Left AlreadyAdmin

keeps :: Group -> Proposal -> Bool
keeps g q
    | isElect (mutation q) =
        proposer q `elem` groupMembers g && null (presentAdmins g)
    | otherwise = proposer q `elem` groupAdmins g

{- | Drop the proposals that lost their standing, and the approvals of
whoever may no longer vote on them: an approval does not come back with a
signer who left, was removed or lost the admin role.
-}
cleanup :: Group -> Group
cleanup g =
    g{proposals = map forget (filter (keeps g) (proposals g))}
  where
    forget q =
        q{approvals = filter (`elem` voters q) (approvals q)}
    voters q
        | isElect (mutation q) = groupMembers g
        | otherwise = groupAdmins g

-- --------------------------------------------------------
-- Going silent
-- --------------------------------------------------------

-- | These go silent together, and their approvals are dropped.
hush :: [Text] -> Group -> (Group, [Happening])
hush who g
    | null who = (g, [])
    | otherwise = (g', [happening (WentSilent who) g g'])
  where
    g' =
        g
            { here = here g `Set.difference` Set.fromList who
            , proposals = map forget (proposals g)
            }
    forget q =
        q{approvals = filter (`notElem` who) (approvals q)}

seenAt :: Group -> Text -> Integer
seenAt g x = Map.findWithDefault 0 x (seen g)

lapse :: Integer -> Group -> (Group, [Happening])
lapse t g =
    hush
        [ x
        | x <- presentMembers g
        , seenAt g x + silence (config g) < t
        ]
        g

-- --------------------------------------------------------
-- Taking effect
-- --------------------------------------------------------

{- | Take the proposal off the open ones at @t@, apply its change if
it is still valid, drop the proposals that lost their standing with
it, and silence whoever new settings leave behind.
-}
enact :: Integer -> Proposal -> Group -> (Group, [Happening])
enact t q g =
    case validAt g0 (mutation q) of
        Left _ -> (g0, [])
        Right () ->
            let g1 = applyMutation t (mutation q) g0
                (g2, hs) = lapse t (cleanup g1)
            in  (g2, happening (mutationChange (mutation q)) g0 g1 : hs)
  where
    g0 =
        g
            { proposals =
                filter ((/= proposalId q) . proposalId) (proposals g)
            }

-- | Enact, one at a time, what a majority of all admins approved.
enactFull :: Integer -> Group -> (Group, [Happening])
enactFull t g = case find (passesFull g) (proposals g) of
    Nothing -> (g, [])
    Just q ->
        let (g', hs) = enact t q g
            (g'', hs') = enactFull t g'
        in  (g'', hs <> hs')

-- --------------------------------------------------------
-- Time passing
-- --------------------------------------------------------

data Tick
    = Silence [Text]
    | Deadline Proposal

-- | The first of the entries with the smallest instant.
earliest :: [(Integer, a)] -> Maybe (Integer, a)
earliest = foldr pick Nothing
  where
    pick x = \case
        Just y | fst y < fst x -> Just y
        _ -> Just x

{- | The next thing to happen by itself up to @t@; at equal instants
silence comes before a deadline.
-}
nextTick :: Integer -> Integer -> Group -> Maybe (Integer, Tick)
nextTick now t g = case (quiet, earliest deadlines) of
    (Just s, Just (i, q))
        | i < fst s -> Just (i, Deadline q)
        | otherwise -> Just s
    (Just s, Nothing) -> Just s
    (Nothing, Just (i, q)) -> Just (i, Deadline q)
    (Nothing, Nothing) -> Nothing
  where
    silences =
        [ (i, x)
        | x <- presentMembers g
        , let i = max now (seenAt g x + silence (config g) + 1)
        , i <= t
        ]
    quiet = do
        (i, _) <- earliest silences
        pure (i, Silence [x | (j, x) <- silences, j == i])
    deadlines =
        [ (i, q)
        | q <- proposals g
        , Just d <- [due q]
        , let i = max now d
        , i <= t
        ]

tick :: Integer -> Tick -> Group -> (Group, [Happening])
tick i k g = case k of
    Silence who -> hush who g
    Deadline q ->
        let (g', hs) = enact i q g
            (g'', hs') = enactFull i g'
        in  (g'', hs <> hs')

{- | Run the group forward to @t@. Each instant silences a present
member or closes an open proposal, so it ends.
-}
advance :: Integer -> Group -> (Group, [Happening])
advance t g0 = go (lastTime g0) g0
  where
    go now g = case nextTick now t g of
        Nothing -> (g, [])
        Just (i, k) ->
            let (g', hs) = tick i k g
                (g'', hs') = go i g'
            in  (g'', hs <> hs')

-- --------------------------------------------------------
-- One action
-- --------------------------------------------------------

{- | What an action is to the group: its id (the digest a proposal
it opens gets), signer, time and payload.
-}
data Move = Move
    { moveId :: Text
    , mover :: Text
    , moveTime :: Integer
    , moved :: Payload
    }
    deriving stock (Show, Eq)

-- | The move a signed action makes.
moveOf :: Action -> Move
moveOf a = Move (actionDigest a) (signer a) (time a) (payload a)

{- | A recorded action: the group after it, what happened up to it,
the view and threshold its data is judged on, and what it changed.
-}
data Stepped = Stepped
    { stepGroup :: Group
    , passed :: [Happening]
    -- ^ The instants that passed, then the signer coming back
    , stepView :: GroupView
    , stepThreshold :: Threshold
    , stepRules :: Natural
    -- ^ The version of the application's rules it is judged by
    , caused :: [Happening]
    }

direct :: Move -> Group -> Group
direct Move{moveId, mover, moveTime, moved} g = case moved of
    Genesis c k ->
        g
            { groupRoster = Roster [mover] [mover]
            , config = c
            , acceptedKey = k
            }
    Add x ->
        see
            x
            moveTime
            g
                { groupRoster =
                    (groupRoster g){members = x : groupMembers g}
                }
    Leave -> g{groupRoster = without mover (groupRoster g)}
    Propose m ->
        g
            { proposals =
                proposals g <> [Proposal moveId mover m [] Nothing]
            }
    Approve i ->
        g
            { proposals =
                [ if proposalId q == i
                    then q{approvals = approvals q <> [mover]}
                    else q
                | q <- proposals g
                ]
            }
    Withdraw i ->
        g{proposals = filter ((/= i) . proposalId) (proposals g)}
    Present -> g
    App _ -> g
    Come{} -> g
    Vouch{} -> g

directChange :: Move -> Maybe Change
directChange m = case moved m of
    Genesis{} -> Just (Added (mover m))
    Add x -> Just (Added x)
    Leave -> Just (Removed (mover m))
    _ -> Nothing

mark :: Integer -> Integer -> Group -> Proposal -> Proposal
mark skew t g q
    | passesPresent g q =
        q
            { due =
                Just $
                    fromMaybe (t + skew + wait (config g)) (due q)
            }
    | otherwise = q{due = Nothing}

judge :: Integer -> Integer -> Group -> (Group, [Happening])
judge skew t g =
    let (g', hs) = enactFull t (cleanup g)
    in  (g'{proposals = map (mark skew t g') (proposals g')}, hs)

{- | Lean @Group.step@: run forward to the action's time, mark the
signer present, apply the action and judge the open proposals. It
checks nothing; 'membershipOk' and 'fresh' do.
-}
step :: Integer -> Group -> Move -> Stepped
step skew g Move{mover, moveTime, moved = Come to k} =
    arrive skew g mover moveTime (to, k)
step skew g m@Move{mover, moveTime} =
    Stepped
        { stepGroup = g3{lastTime = moveTime, coming = []}
        , passed = before <> back
        , stepView = viewOf g1
        , stepThreshold = thresholdOf (ruleOf (config g1))
        , stepRules = case moved m of
            Genesis c _ -> rulesVersion c
            _ -> rulesVersion (config g1)
        , caused = own <> after
        }
  where
    (g0, before) = advance moveTime g
    -- any admin's signature cancels an election, whatever it goes on to do
    g1 = cleanup (see mover moveTime g0)
    back =
        [ happening (CameBack mover) g0 g1
        | mover `elem` groupMembers g0
        , mover `Set.notMember` here g0
        ]
    g2 = direct m g1
    own = mapMaybe (fmap (\c -> happening c g1 g2)) [directChange m]
    (g3, after) = judge skew moveTime g2
    ruleOf Config{threshold} = threshold

{- | Lean @Group.step@ of a coming. Until more than half of all the admins,
silent or not, have said the same address and key, time does not run,
nothing else happens and nobody is heard. Then the group is there: every
member counts as heard, the open questions about where it is are gone, no
wait has started, and the questions still open are judged.
-}
arrive
    :: Integer
    -> Group
    -> Text
    -> Integer
    -> (Address, ServerKey)
    -> Stepped
arrive skew g who t (to, k)
    | 2 * length saying > length (groupAdmins g) =
        unmoved
            { stepGroup = arrived{lastTime = t, coming = []}
            , passed =
                [ happening (CameBack x) g arrived
                | x <- groupMembers g
                , x `Set.notMember` here g
                ]
            , caused = happening Configured g arrived : after
            }
    | otherwise = unmoved
  where
    said = coming g <> [Coming who to k]
    saying = [x | x <- groupAdmins g, Coming x to k `elem` said]
    landed =
        g
            { seen = foldr (`Map.insert` t) (seen g) (groupMembers g)
            , here = here g <> Set.fromList (groupMembers g)
            , proposals =
                [ q{due = Nothing}
                | q <- proposals g
                , not (ofPlace (mutation q))
                ]
            , place = Just to
            , acceptedKey = k
            , coming = []
            }
    (arrived, after) = judge skew t landed
    -- what a coming that brings nothing leaves
    unmoved =
        Stepped
            { stepGroup = g{coming = said, lastTime = t}
            , passed = []
            , stepView = viewOf g
            , stepThreshold = thresholdOf (ruleOf (config g))
            , stepRules = rulesVersion (config g)
            , caused = []
            }
    ruleOf Config{threshold} = threshold
    ofPlace = \case
        MoveTo{} -> True
        Accept{} -> True
        _ -> False

{- | The group an action is judged against: run forward to its time, but
for a coming, which leaves time where it was.
-}
judgedOn :: Integer -> Payload -> Group -> Group
judgedOn t p g = case p of
    Come{} -> g
    _ -> fst (advance t g)

{- | Not before the group's last action, not after the server's clock
@now@, and not more than @skew@ older than it.
-}
fresh
    :: Integer
    -> Integer
    -> Integer
    -> Integer
    -> Either GroupRefusal ()
fresh skew now lastT t = do
    unless (lastT <= t) $ Left TimeBeforeLast
    unless (t <= now) $ Left TimeAhead
    unless (now <= t + skew) $ Left TimeTooOld

{- | Lean @membershipOk@, after the signer is known to be a member:
the rules for a move against the group run forward to its time with
the signer present. @ours@ refuses an identity whose KEL is not hosted or
was made for another group.
-}
membershipOk
    :: Integer
    -> (Text -> Either GroupRefusal ())
    -> Group
    -> Move
    -> Either GroupRefusal ()
membershipOk skew ours g m@Move{mover, moved} = case moved of
    Genesis c _ ->
        unless (configValid skew c) $ Left InvalidConfig
    Add x -> do
        byAdmin
        ours x
        when (x `elem` groupMembers g) $ Left AlreadyMember
    Propose q -> do
        unless (isElect q) byAdmin
        case q of
            Configure c ->
                unless (configValid skew c) $ Left InvalidConfig
            _ -> pure ()
        validAt g q
    Approve i -> do
        q <-
            maybe (Left NoSuchProposal) Right $
                find ((== i) . proposalId) (proposals g)
        when (mover `elem` approvals q) $ Left AlreadyApproved
        let voters
                | isElect (mutation q) = presentMembers g
                | otherwise = presentAdmins g
        if isElect (mutation q)
            then unless (null (presentAdmins g)) $ Left AdminPresent
            else byAdmin
        when (mover == proposer q && voters /= [mover]) $
            Left OwnProposal
    -- open, and the signer's own: approvals already given do not matter
    Withdraw i -> do
        q <-
            maybe (Left NoSuchProposal) Right $
                find ((== i) . proposalId) (proposals g)
        unless (mover == proposer q) $ Left NotProposer
    Leave ->
        unless (guardOk (groupRoster (direct m g))) $
            Left LastAdmin
    Present -> pure ()
    App _ -> pure ()
    Vouch{} -> byAdmin
    -- where the group is already, too: only a server that waits for it, as
    -- one does after a start over, takes it at all
    Come to k -> do
        byAdmin
        when (Coming mover to k `elem` coming g) $ Left AlreadySaid
  where
    byAdmin = unless (mover `elem` groupAdmins g) $ Left NotAnAdmin

-- --------------------------------------------------------
-- Chains
-- --------------------------------------------------------

{- | The admitted actions of one group, and their replay: from its founding, or
from a checkpoint.
-}
data Chain
    = Chain (Either Checkpoint Action) (Seq Action) Group (Maybe [Holder])
    deriving stock (Show, Eq)

{- | Lean @Brief@ of one group: what it has come to at one action, whole, so
that nothing of the history before is needed. See "KelGroups.Checkpoint".
-}
data Checkpoint = Checkpoint
    { pointGroup :: Text
    , pointHead :: Text
    -- ^ The digest of the action it stands at
    , pointCount :: Int
    -- ^ How many actions the group had with that one
    , pointState :: Group
    , pointMadeFor :: [Holder]
    -- ^ For whom the group's key was last made
    , pointPeople :: [Standing]
    -- ^ Everybody who ever took part, in the order of the identifiers
    , pointKey :: KeyThen
    , pointInside :: Text
    -- ^ What the application has come to, locked for the members
    }
    deriving stock (Show, Eq)

-- | The change that brought the key in force at a checkpoint.
data KeyThen = KeyThen
    { keyThenAt :: Text
    -- ^ The digest of the action that brought it
    , keyThenPrev :: Text
    -- ^ The head that action went on from, empty at the founding
    , keyThenPrint :: Text
    , keyThenCopies :: [KeyCopy]
    }
    deriving stock (Show, Eq)

-- | Lean @Holder@: a member, and the key they sign with.
type Holder = (Text, Text)

{- | Lean @madeFor@: for whom the group's key was last made, none in a group
that has no key.
-}
chainLocked :: Chain -> Maybe [Holder]
chainLocked (Chain _ _ _ h) = h

-- | The actions of a chain, genesis first, or those after its checkpoint.
chainActions :: Chain -> [Action]
chainActions (Chain begun rest _ _) = foldr (:) (toList rest) begun

-- | The checkpoint a chain goes on from.
chainCheckpoint :: Chain -> Maybe Checkpoint
chainCheckpoint (Chain begun _ _ _) = either Just (const Nothing) begun

-- | How many actions the group has had, those before a checkpoint included.
chainCount :: Chain -> Int
chainCount (Chain begun rest _ _) = either pointCount (const 1) begun + length rest

-- | A group as a checkpoint has it, with no action after.
fromCheckpoint :: Checkpoint -> Chain
fromCheckpoint c =
    Chain (Left c) Seq.empty (pointState c) (Just (pointMadeFor c))

{- | A group as its last action left it, and nothing of how it came there: with
this group identifier, last action, number of actions, and everybody who ever
took part. It takes the next action as the whole chain does (Lean
@same_as_with_the_history@). It is for who has the history elsewhere: no
'Checkpoint' can be made of it, and no change of key is found in it.
-}
restingChain
    :: Text -> Text -> Int -> Group -> Maybe [Holder] -> [Standing] -> Chain
restingChain pointGroup pointHead pointCount g holders pointPeople =
    Chain (Left resting) Seq.empty g holders
  where
    resting =
        Checkpoint
            { pointGroup
            , pointHead
            , pointCount
            , pointState = g
            , pointMadeFor = fromMaybe [] holders
            , pointPeople
            , pointKey = KeyThen T.empty T.empty T.empty []
            , pointInside = T.empty
            }

-- | The identifier of the group.
chainId :: Chain -> Text
chainId (Chain begun _ _ _) = either pointGroup gid begun

-- | The group of a chain, as of its last action.
chainGroup :: Chain -> Group
chainGroup (Chain _ _ g _) = g

-- | Lean @head@: the digest of the latest admitted action.
head :: Chain -> Text
head (Chain begun rest _ _) = case viewr rest of
    EmptyR -> either pointHead actionDigest begun
    _ :> a -> actionDigest a

-- | Members and admins as of the last action.
roster :: Chain -> Roster
roster = groupRoster . chainGroup

-- | Who has signed for a checkpoint (Lean @Vouch@).
data Vouching = Vouching
    { vouchers :: [Text]
    -- ^ Admins when they signed, each once, the first one first
    , notVouching :: [Text]
    -- ^ The other admins there are
    , vouchedEnough :: Bool
    -- ^ More had signed than had not, now or at any time before
    }
    deriving stock (Show, Eq)

{- | Lean @enoughEver@: who has signed for the checkpoint of the action with
this digest and with this print, among the actions after it, given the group
as it was then.
-}
vouching :: Group -> Text -> Text -> [Action] -> Vouching
vouching at0 d n = snd . foldl' one (at0, start)
  where
    start = Vouching [] (groupAdmins at0) False
    one (g, Vouching{vouchers, vouchedEnough}) a =
        let g' = stepGroup (step clockSkew g (moveOf a))
            signs =
                payload a == Vouch d n
                    && signer a `elem` groupAdmins g'
                    && signer a `notElem` vouchers
            who = if signs then vouchers <> [signer a] else vouchers
            others = filter (`notElem` who) (groupAdmins g')
        in  ( g'
            , Vouching who others (vouchedEnough || length others < length who)
            )

{- | What everybody can read of the checkpoint of the action at this place,
the founding being the first: all but what is locked for the members, which is
left empty. Whoever has the history up to there can say it, and so tell a
checkpoint of this group from one made up. Nothing when the place is not in
this history, or the group had no key there.
-}
cutAt :: Map Text MemberKel -> Chain -> Int -> Maybe Checkpoint
cutAt kels chain n = do
    guard (before <= n && n <= chainCount chain)
    there <-
        if n == chainCount chain
            then Just chain
            else case (point, upTo) of
                (Just c, _) -> rightly (goingOn people (fromCheckpoint c) upTo)
                (Nothing, g : rest) -> rightly (chainFrom people g rest)
                (Nothing, []) -> Nothing
    pointMadeFor <- chainLocked there
    pointKey <-
        listToMaybe . reverse $
            maybeToList (pointKey <$> point)
                <> [ KeyThen
                        { keyThenAt = actionDigest a
                        , keyThenPrev = fromMaybe T.empty (prev a)
                        , keyThenPrint = keyPrint
                        , keyThenCopies = keyCopies
                        }
                   | a <- upTo
                   , Just KeyChange{keyPrint, keyCopies} <-
                        [keyChange (locking a)]
                   ]
    pointPeople <-
        traverse
            (people >=> Kel.standingAmong (Set.fromList (map actionDigest upTo)))
            (Set.toAscList (chainPeople there))
    pure
        Checkpoint
            { pointGroup = chainId chain
            , pointHead = head there
            , pointCount = n
            , pointState = chainGroup there
            , pointMadeFor
            , pointPeople
            , pointKey
            , pointInside = T.empty
            }
  where
    rightly = either (const Nothing) Just
    people = (`Map.lookup` kels)
    point = chainCheckpoint chain
    before = maybe 0 pointCount point
    upTo = take (n - before) (chainActions chain)

-- --------------------------------------------------------
-- Group index
-- --------------------------------------------------------

{- | Where a group's history lies: its head and, for every identity
that signed an action of the group or was the target of an @add@,
former members included, the tip of its KEL, by prefix. Not
evidence: a reader re-checks everything it fetches from it.
-}
data GroupIndex = GroupIndex
    { indexHead :: Text
    , indexKels :: [(Text, Text)]
    -- ^ prefix and KEL tip, sorted by prefix, no duplicates
    }
    deriving stock (Show, Eq)

-- | The index of a chain over the hosted KELs.
groupIndex :: Map Text MemberKel -> Chain -> GroupIndex
groupIndex kels chain =
    GroupIndex
        { indexHead = head chain
        , indexKels =
            [ (pfx, Kel.tip kel)
            | pfx <- Set.toAscList (chainPeople chain)
            , Just kel <- [Map.lookup pfx kels]
            ]
        }

-- | Everyone who is or was in the group of a chain.
chainPeople :: Chain -> Set Text
chainPeople chain =
    Set.fromList $
        foldMap (map standingPrefix . pointPeople) (chainCheckpoint chain)
            <> toList (peopleOf (chainActions chain))

-- | Who signed one of these actions, or was let in by one.
peopleOf :: [Action] -> Set Text
peopleOf = Set.fromList . concatMap involved
  where
    involved a = case payload a of
        Add x -> [signer a, x]
        _ -> [signer a]

-- --------------------------------------------------------
-- Admission
-- --------------------------------------------------------

{- | Lean @Server@: hosted member KELs by prefix, group chains by group
id, and for each group the address its admins had last moved it to when
it was started here; none for a group founded here.
-}
data Hosted = Hosted
    { hostedKels :: Map Text MemberKel
    , hostedChains :: Map Text Chain
    , hostedSince :: Map Text Address
    , hostedWaits :: Map Text Address
    {- ^ The groups this server does not serve yet, with the address it
    waits for them at
    -}
    , hostedLeft :: Set Text
    {- ^ Lean @Server.left@: those of the waited for that had left this
    server
    -}
    }
    deriving stock (Show, Eq)

-- | What an admission answers: the group, its head, the signer and @s@.
data Admission = Admission
    { admittedGroup :: Text
    , admittedHead :: Text
    , admittedPrefix :: Text
    , admittedSn :: Int
    }
    deriving stock (Show, Eq)

{- | An admissible action: the state with it appended, the answer, and
what it did to its group, for the application to see.
-}
data Admitted = Admitted
    { admittedState :: Hosted
    , admission :: Admission
    , admittedMove :: Move
    , admittedStep :: Stepped
    }

-- | Why an action is refused. A refused action changes nothing.
data GroupRefusal
    = -- | The interaction's @a@ is not exactly one group anchor
      NotAGroupAction Text
    | -- | The KEL rule refuses the event, or its signer is not hosted
      KelRefused KelRefusal
    | -- | No chain has the action's group id
      NoSuchGroup
    | -- | The signer is not a member of the group at the action's time
      NotAMember
    | -- | @prev@ is not the group head
      PrevNotHead
    | -- | A genesis whose group id already has a chain
      GroupExists
    | -- | The time is before the group's last action
      TimeBeforeLast
    | -- | The time is ahead of the server's clock
      TimeAhead
    | -- | The time is older than the allowed skew
      TimeTooOld
    | -- | Periods not above the skew, or a threshold out of range
      InvalidConfig
    | -- | An action only admins may sign, by a member who is no admin
      NotAnAdmin
    | -- | An add of an identity whose KEL is not hosted
      MemberNotHosted
    | -- | An add of an identity made for, or to found, another group
      MadeForAnotherGroup
    | -- | A genesis by an identity made for a group
      NotAFounder
    | -- | An add of a current member
      AlreadyMember
    | -- | A change aimed at an identity that is no member
      TargetNotMember
    | -- | A grant or election of a current admin
      AlreadyAdmin
    | -- | A revocation of an identity that is no admin
      TargetNotAdmin
    | -- | The change would leave members and no admin
      LastAdmin
    | -- | No open proposal has this id
      NoSuchProposal
    | -- | The signer already approved the proposal
      AlreadyApproved
    | -- | A proposer approving while other voters are present
      OwnProposal
    | -- | Taking back a proposal somebody else made
      NotProposer
    | -- | An election while an admin is present
      AdminPresent
    | -- | An election of a silent member
      CandidateSilent
    | -- | A move to the address the group was last moved to
      AlreadyThere
    | -- | The key the group has accepted already
      AlreadyAccepted
    | {- | The server waits for the admins to say the group comes to it, at
      this address: it takes nothing else of the group
      -}
      WaitingFor Address
    | -- | A word that the group comes, to a server that has it already
      ServedHere
    | -- | The admin has said it already
      AlreadySaid
    | -- | A genesis with the key of another server
      KeyOfAnotherServer
    | -- | An older version of the application's rules
      OlderRules
    | -- | A version of the application's rules that is not here
      RulesNotHere Natural
    | -- | Something locked, or a key, in a group that has no key
      NotLocked
    | {- | Something for the application that everybody can read, in a
      group that has a key
      -}
      InClear
    | {- | The key is not for those who should read now, and the action
      brings no other
      -}
      KeyNeeded
    | {- | The key it brings has not one copy for each of those who should
      read, and for the key they sign with
      -}
      KeyNotForThem
    | -- | A change of key whose copies are made by another recipe
      UnknownRecipe
    | -- | The group is no longer here: its admins moved it to this address
      MovedAway Address
    | -- | The application refuses its own data
      ApplicationRefused AppRefusal
    deriving stock (Show, Eq)

{- | Lean @admit@ at the clock @now@ of the server with this key: the action
appended to
its signer's KEL and its group's chain, or the first refusal. The
application's judgement of its own data is not made here.
-}
admit
    :: ServerKey
    -> Integer
    -> Hosted
    -> SignedEvent
    -> Either GroupRefusal Admitted
admit key now Hosted{hostedKels, hostedChains, hostedSince, hostedWaits, hostedLeft} se = do
    a <- case decodeAction se of
        -- as in a history: what can be checked of it comes first
        Left (KelRefused NewerKind) -> do
            kel <-
                maybe (Left (KelRefused Unhosted)) Right $
                    Map.lookup (eventPrefix (event se)) hostedKels
            _ <- first KelRefused $ appendInteraction kel se
            Left (KelRefused NewerKind)
        decoded -> decoded
    kel <-
        maybe (Left (KelRefused Unhosted)) Right $
            Map.lookup (signer a) hostedKels
    kel' <- first KelRefused $ appendInteraction kel se
    let waitsAt = Map.lookup (gid a) hostedWaits
    (chain, stepped) <-
        extend
            (`Map.lookup` hostedKels)
            (Just (Server now (Map.lookup (gid a) hostedSince) key waitsAt))
            (Map.lookup (gid a) hostedChains)
            a
    -- a group waited for is served once it is at that address with this key,
    -- and, if it was before, once no signature waits for others
    let Group{place, acceptedKey, coming} = chainGroup chain
        arrived =
            isJust waitsAt
                && place == waitsAt
                && acceptedKey == key
                && null coming
    pure
        Admitted
            { admittedState =
                Hosted
                    { hostedKels = Map.insert (signer a) kel' hostedKels
                    , hostedChains = Map.insert (gid a) chain hostedChains
                    , hostedSince
                    , hostedWaits =
                        if arrived
                            then Map.delete (gid a) hostedWaits
                            else hostedWaits
                    , hostedLeft =
                        if arrived
                            then Set.delete (gid a) hostedLeft
                            else hostedLeft
                    }
            , admission = answer a
            , admittedMove = moveOf a
            , admittedStep = stepped
            }

{- | The version of the application's rules that an action asks for: by founding
the group with it, by proposing it, or by approving who did (Lean
@Versions.offers@). In force where nobody has it, it would leave the group
unreadable for good, so a server does not take it and no program signs it.
-}
asksForRules :: Group -> Payload -> Maybe Natural
asksForRules g = \case
    Genesis c _ -> Just (rulesVersion c)
    Propose m -> wanted m
    Approve i ->
        listToMaybe
            ( mapMaybe
                (wanted . mutation)
                (filter ((== i) . proposalId) (proposals g))
            )
    _ -> Nothing
  where
    wanted = \case
        Configure c -> Just (rulesVersion c)
        _ -> Nothing

{- | Lean @groupOk@: the group conditions of admission for a move, and
the step it then takes. At the server's clock the time must be
'fresh'; replaying, without a clock, it must only not go back. The
signer is a member once what was due has happened, or the move is a
genesis, and 'membershipOk' holds with the signer present.
-}
groupOk
    :: Integer
    -> (Text -> Either GroupRefusal ())
    -> Maybe Integer
    -> Group
    -> Move
    -> Either GroupRefusal Stepped
groupOk skew ours clock g m@Move{mover, moveTime, moved} = do
    case clock of
        Just now -> fresh skew now (lastTime g) moveTime
        Nothing ->
            unless (lastTime g <= moveTime) $ Left TimeBeforeLast
    let settled = judgedOn moveTime moved g
    unless (isGenesis moved || mover `elem` groupMembers settled) $
        Left NotAMember
    membershipOk skew ours (see mover moveTime settled) m
    pure (step skew g m)

isGenesis :: Payload -> Bool
isGenesis = \case
    Genesis{} -> True
    _ -> False

-- | What the rules ask of the server an action reaches.
data Server = Server
    { serverClock :: Integer
    , serverSince :: Maybe Address
    -- ^ 'hostedSince' of the action's group
    , serverSigns :: ServerKey
    , serverWaits :: Maybe Address
    -- ^ 'hostedWaits' of the action's group
    }

{- | Where the group is now, when that is no longer the server that was
given it at this address.
-}
awayFrom :: Maybe Address -> Group -> Maybe Address
awayFrom since g
    | place g == since = Nothing
    | otherwise = place g

{- | Lean @Server.wentTo@: where the server says a group that left it went,
as its history has it, also while it waits for the group again.
-}
whereItWent :: Hosted -> Text -> Maybe Address
whereItWent h@Hosted{hostedChains, hostedLeft} g
    | Set.member g hostedLeft = do
        chain <- Map.lookup g hostedChains
        let Group{place} = chainGroup chain
        place
    | otherwise = movedAway h g

{- | Where the group is now, when its admins moved it away from this
server: nothing more of it, nor of the identities made for it, is
recorded here.
-}
movedAway :: Hosted -> Text -> Maybe Address
movedAway Hosted{hostedChains, hostedSince, hostedWaits} g = do
    guard (Map.notMember g hostedWaits)
    chain <- Map.lookup g hostedChains
    awayFrom (Map.lookup g hostedSince) (chainGroup chain)

{- | Lean @Server.takes@. The group is as it was recorded and as it is
run forward to the action's time. When a move that was waiting has
come to its instant, only a bare sign of presence is taken, by which
the move is recorded.

A server waiting for the group takes only the word that it comes there,
to a server with this key; one that serves it takes no such word.
-}
stillHere
    :: Server -> Group -> Group -> Action -> Either GroupRefusal ()
stillHere Server{serverSince, serverSigns, serverWaits} recorded settled a =
    case serverWaits of
        Just there ->
            unless (payload a == Come there serverSigns) $
                Left (WaitingFor there)
        Nothing -> do
            mapM_ (Left . MovedAway) (awayFrom serverSince recorded)
            case payload a of
                Come{} -> Left ServedHere
                _ -> pure ()
            unless (payload a == Present && isNothing (content (locking a))) $
                mapM_ (Left . MovedAway) (awayFrom serverSince settled)

{- | Lean @Locked.takes@: for whom the group's key is made after this action,
given for whom it was before and who should read the action. A new key has a
copy for each of them and for nobody else, and may be missing only when the
last one was made for the same. A replacement of a member's key is not on the
group's line: only the server the action reaches knows which key was theirs at
that moment, and who replays asks that it was theirs once.
-}
keyKept
    :: (Text -> Maybe MemberKel)
    -> Bool
    -> Action
    -> Maybe [Holder]
    -> [Text]
    -> Either GroupRefusal (Maybe [Holder])
keyKept people live a before readers = case before of
    Nothing -> do
        unless (locking a == noLocking) $ Left NotLocked
        pure Nothing
    Just old -> do
        case payload a of
            App _ -> Left InClear
            _ -> pure ()
        case keyChange (locking a) of
            Nothing -> Just old <$ unless (fits old) (Left KeyNeeded)
            Just KeyChange{keyRecipe, keyCopies} -> do
                -- There is one recipe yet, so its number cannot go back; a
                -- second one must be refused after it was used
                unless (keyRecipe == recipe) $ Left UnknownRecipe
                let new = [(copyMember c, copyWith c) | c <- keyCopies]
                Just new <$ unless (fits new) (Left KeyNotForThem)
  where
    fits hs = map fst hs == Set.toAscList (Set.fromList readers) && all theirs hs
    theirs (x, k) = maybe False ((k `elem`) . keysOf) (people x)
    keysOf kel
        | live = take 1 (fst (currentKeys kel))
        | otherwise = everyKey kel

{- | The members of a group that has a key, or would have one, as somebody who
knows their KELs makes it for them.
-}
holdersOf :: Map Text MemberKel -> [Text] -> Maybe [Holder]
holdersOf kels = traverse one . Set.toAscList . Set.fromList
  where
    one x = do
        kel <- Map.lookup x kels
        (x,) <$> listToMaybe (fst (currentKeys kel))

{- | A genesis of an unused id by an identity made to found it, at a server
with the key of this one, or an
existing group whose head is
@prev@ and whose settled members include the signer; then 'groupOk'. At a
server, the group must also be 'stillHere'.
-}
extend
    :: (Text -> Maybe MemberKel)
    -> Maybe Server
    -> Maybe Chain
    -> Action
    -> Either GroupRefusal (Chain, Stepped)
extend people server mchain a = case (payload a, mchain) of
    (Genesis _ k, Nothing) -> do
        unless (home (signer a) == Just (gid a)) $ Left NotAFounder
        unless (all ((== k) . serverSigns) server) $ Left KeyOfAnotherServer
        stepped <- check emptyGroup
        made <- keyed ([] <$ keyChange (locking a)) [signer a]
        pure (Chain (Right a) Seq.empty (stepGroup stepped) made, stepped)
    (Genesis{}, Just _) -> Left GroupExists
    (_, Nothing) -> Left NoSuchGroup
    (_, Just chain@(Chain begun rest group before)) -> do
        let settled = judgedOn (time a) (payload a) group
        unless (signer a `elem` groupMembers settled) $
            Left NotAMember
        mapM_ (\s -> stillHere s group settled a) server
        unless (prev a == Just (head chain)) $ Left PrevNotHead
        stepped <- check group
        -- a coming changes neither the members nor the group's key
        made <- case payload a of
            Come{} -> pure before
            _ ->
                keyed
                    before
                    (groupMembers settled <> [x | Add x <- [payload a]])
        pure (Chain begun (rest |> a) (stepGroup stepped) made, stepped)
  where
    home x = kelHome <$> people x
    keyed = keyKept people (isJust server) a
    check group =
        groupOk clockSkew ours (serverClock <$> server) group (moveOf a)
    ours x = case home x of
        Nothing -> Left MemberNotHosted
        Just g -> unless (g == gid a) $ Left MadeForAnotherGroup

answer :: Action -> Admission
answer a =
    Admission
        { admittedGroup = gid a
        , admittedHead = actionDigest a
        , admittedPrefix = signer a
        , admittedSn = eventSequenceNumber (event (signed a))
        }

{- | The admission of an action whose signed bytes and signatures are
those of an event already in its signer's KEL: a retried submission,
answered as its admission was. Identity is the canonical
serialization, not 'Event' equality: JSON numbers in the anchor
compare by value, so @1@ and @1.0@ are equal events with different
bytes, and the second is no retry.
-}
retried :: Hosted -> SignedEvent -> Maybe Admission
retried Hosted{hostedKels} se = do
    a <- either (const Nothing) Just (decodeAction se)
    kel <- Map.lookup (signer a) hostedKels
    stored <-
        find
            ((== eventSequenceNumber (event se)) . eventSequenceNumber . event)
            $ kelEvents kel
    retriedAs stored a

-- | The same, given what is stored with its number in its signer's history.
retriedAs :: SignedEvent -> Action -> Maybe Admission
retriedAs stored a =
    answer a
        <$ guard
            ( serializeEvent (event stored) == serializeEvent (event se)
                && signatures stored == signatures se
            )
  where
    se = signed a

{- | The chain of a line of actions, oldest first, genesis included,
each meeting the group conditions of admission at its position, the
server's clock apart: times only have to not go back. @people@ are the
hosted KELs. Fails with the
first action that does not.
-}
chainFrom
    :: (Text -> Maybe MemberKel)
    -> Action
    -> [Action]
    -> Either (Action, GroupRefusal) Chain
chainFrom people g rest = do
    start <- first (g,) $ fst <$> extend people Nothing Nothing g
    goingOn people start rest

-- | The same, going on from a chain.
goingOn
    :: (Text -> Maybe MemberKel)
    -> Chain
    -> [Action]
    -> Either (Action, GroupRefusal) Chain
goingOn people =
    foldM $ \chain a ->
        first (a,) $ fst <$> extend people Nothing (Just chain) a

{- | Rebuild every chain from the interactions of the hosted KELs.
Each must be a group action, and each group must be one line of
@prev@ links from its only genesis (Lean @ChainLine@) that 'chainFrom'
accepts.
-}
rebuildChains
    :: Map Text MemberKel -> Either String (Map Text Chain)
rebuildChains kels = do
    actions <- traverse toAction interactions
    let geneses = [a | a <- actions, isGenesis (payload a)]
        links =
            Map.fromListWith
                (flip (<>))
                [((gid a, h), [a]) | a <- actions, Just h <- [prev a]]
    chains <- traverse (line (length actions) links) geneses
    unless (Set.size (Set.fromList (map gid geneses)) == length geneses) $
        Left "a group is founded twice"
    unless
        (sum (map (length . chainActions) chains) == length actions)
        $ Left "an action's prev does not resolve in its group's chain"
    pure $ Map.fromList [(chainId c, c) | c <- chains]
  where
    interactions =
        [ se
        | kel <- Map.elems kels
        , se@SignedEvent{event = Interaction{}} <- kelEvents kel
        ]
    toAction se =
        first (\r -> at se <> ": not a group action, " <> show r) $
            decodeAction se
    line fuel links g = do
        rest <- follow fuel (actionDigest g)
        first
            (\(a, r) -> at (signed a) <> ": " <> show r)
            (chainFrom (`Map.lookup` kels) g rest)
      where
        named = "group " <> T.unpack (gid g)
        follow n h
            | n < 0 = Left (named <> ": prev links loop")
            | otherwise =
                case Map.findWithDefault [] (gid g, h) links of
                    [] -> Right []
                    [a] -> (a :) <$> follow (n - 1) (actionDigest a)
                    _ -> Left (named <> ": two actions with one prev")
    at SignedEvent{event} =
        T.unpack (eventDigest event)
