{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Kel.Store
Description : Member KELs and group chains in the server database
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The hosted member KELs, one row per event in the
@member_kel_events@ table of the server database file, which this
store opens and closes itself; it creates only that table and
neither reads nor drops any other table the file holds, but
@group_since@, @waiting_since@ and @removed_history@: prefix, sequence
number, canonical event bytes, indexed signatures and digest,
unique on (prefix, sequence number). Group actions are interaction
rows of those KELs; the group chains, their groups and the state of
the application are derived from them in memory and never stored
apart.

Stored KELs are not trusted: opening re-checks every stored KEL
with the KERI rule of "KelGroups.Kel", rebuilds every chain with
"KelGroups.Group", replays the application over it and refuses to
open on a violation. A database holding group actions from before
actions carried a time is refused: there is no migration. A group that came from
another server also has a row in @group_since@: the address its admins
had last moved it to by then. Member
events and group actions are decided against the in-memory state
and persisted under one lock: a refusal writes nothing, an
acceptance is one SQLite transaction and the state in
memory is replaced only after it succeeds, in one step no
asynchronous exception can split.

The store is opened with the application's rules and a clock. The
clock is read once for each admission; how far behind it a signed time
may be is 'KelGroups.Group.clockSkew'. Reopening looks at it only when
an earlier version did not keep since when an identity waits.

Anybody can make identities and have them hosted, so what is kept of
those in no group is limited ('Waiting'): they are forgotten after some
time, when the next event comes, and over a number of events the one
who has waited longest gives way to a newcomer. Who was removed from a
group adds only so many events to their own history. Members do not
notice: their identities are kept and take rotations as before.
-}
module KelGroups.Kel.Store
    ( MemberKels
    , openMemberKels
    , openMemberKelsWith
    , Waiting (..)
    , publicWaiting
    , closeMemberKels
    , submitMemberEvent
    , lookupMemberKel
    , admitAction
    , startFrom
    , StoreRefusal (..)
    , hostedNow
    , lookupChain
    , lookupGroup
    , lookupIndexed
    , lookupApplication
    ) where

import Control.Concurrent.MVar (MVar, newMVar, withMVar)
import Control.Concurrent.STM
    ( TVar
    , atomically
    , newTVarIO
    , readTVarIO
    , writeTVar
    )
import Control.Exception (bracketOnError, uninterruptibleMask_)
import Control.Monad (forM_, unless, when)
import Data.Aeson (eitherDecodeStrict)
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Bifunctor (first)
import Data.ByteString.Lazy qualified as LBS
import Data.Function (on)
import Data.List (groupBy)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Database.SQLite.Simple
    ( Connection
    , Only (..)
    , close
    , execute
    , execute_
    , open
    , query
    , query_
    , withImmediateTransaction
    )
import KelGroups.Address (Address, address, addressText)
import KelGroups.App (AppRefusal, AppRules (..))
import KelGroups.Copy
    ( Copy (..)
    , How
    , StartRefusal
    , Started (..)
    , startGroup
    )
import KelGroups.Group
    ( Action (..)
    , Admission (..)
    , Admitted (..)
    , Chain
    , Group (groupRoster)
    , GroupIndex
    , GroupRefusal (..)
    , Hosted (..)
    , Payload (..)
    , Roster (..)
    , admit
    , advance
    , chainGroup
    , chainPeople
    , clockSkew
    , decodeAction
    , groupIndex
    , movedAway
    , rebuildChains
    , retried
    )
import KelGroups.Kel
    ( KelRefusal (..)
    , MemberKel
    , host
    , kelEvents
    , kelHome
    , kelPrefix
    , replayKel
    , rotate
    )
import KelGroups.Kel.Codec
    ( decodeEvent
    , decodeSignatures
    , encodeSignatures
    )
import KelGroups.Replay (applyStep, replayChain)
import Keri.Event
    ( Event (..)
    , eventDigest
    , eventPrefix
    , eventSequenceNumber
    , eventType
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))

{- | The hosted member KELs, the group chains derived from them and the
application state of each group.
-}
data MemberKels s = MemberKels
    { mksConn :: Connection
    , mksLock :: MVar ()
    -- ^ Serializes submissions and admissions: decide, insert, publish
    , mksWaiting :: Waiting
    , mksRules :: AppRules s
    , mksClock :: IO Integer
    -- ^ The current time in seconds
    , mksState :: TVar (Hosted, Map Text s)
    -- ^ KELs, chains and application states, as committed
    }

-- | A stored event row: prefix, sn, event bytes, signatures, digest.
type Row = (Text, Int, Text, Text, Text)

{- | Open the database file, create the member KEL table if absent,
load every stored KEL, re-checking each with the KERI rule, rebuild
every group chain with the admission conditions and replay the
application over it. Fails, with the file closed, if any stored KEL
breaks the rule, any chain is not one line of admissible actions from
its genesis, or the application refuses one of them.
-}
openMemberKels
    :: AppRules s -> IO Integer -> FilePath -> IO (MemberKels s)
openMemberKels = openMemberKelsWith publicWaiting

-- | What is kept of identities that are in no group.
data Waiting = Waiting
    { waitingForGroup :: Int
    -- ^ Events of those who wait to be added to one group that is here
    , waitingElsewhere :: Int
    {- ^ Events of all others: who has yet to found a group, or names one
    that is not here
    -}
    , waitingSeconds :: Integer
    -- ^ After this long an identity is forgotten
    , waitingAfterRemoval :: Int
    {- ^ Events one removed from a group may still add to their own
    history
    -}
    }

{- | 200 events for each group, 2000 for all others, 30 days, and 100
events of one removed.
-}
publicWaiting :: Waiting
publicWaiting =
    Waiting
        { waitingForGroup = 200
        , waitingElsewhere = 2000
        , waitingSeconds = 30 * 24 * 60 * 60
        , waitingAfterRemoval = 100
        }

-- | The same, with other limits.
openMemberKelsWith
    :: Waiting
    -> AppRules s
    -> IO Integer
    -> FilePath
    -> IO (MemberKels s)
openMemberKelsWith waiting rules clock path =
    bracketOnError (open path) close $ \conn -> do
        -- Somebody may be reading the file while it is served, as who
        -- copies it: a write waits for them instead of failing
        execute_ conn "PRAGMA busy_timeout = 30000"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS member_kel_events \
            \( prefix TEXT NOT NULL \
            \, sn INTEGER NOT NULL \
            \, event_bytes TEXT NOT NULL \
            \, signatures TEXT NOT NULL \
            \, digest TEXT NOT NULL \
            \, PRIMARY KEY (prefix, sn) \
            \)"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS group_since \
            \( group_id TEXT PRIMARY KEY \
            \, address TEXT NOT NULL \
            \)"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS removed_history \
            \( prefix TEXT PRIMARY KEY \
            \, events INTEGER NOT NULL \
            \)"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS waiting_since \
            \( prefix TEXT PRIMARY KEY \
            \, time INTEGER NOT NULL \
            \)"
        came <-
            query_ conn "SELECT group_id, address FROM group_since"
        rows <-
            query_
                conn
                "SELECT prefix, sn, event_bytes, signatures, digest \
                \FROM member_kel_events ORDER BY prefix, sn"
        state <-
            either
                (fail . ("member KEL store refuses to open: " <>))
                pure
                $ do
                    kels <- loadKels rows
                    chains <- rebuildChains kels
                    since <- Map.fromList <$> traverse (cameFrom chains) came
                    apps <- traverse (application rules) chains
                    pure
                        ( Hosted
                            { hostedKels = kels
                            , hostedChains = chains
                            , hostedSince = since
                            }
                        , apps
                        )
        known <-
            Set.fromList . map fromOnly
                <$> query_ conn "SELECT prefix FROM waiting_since"
        let hosted = fst state
            unknown =
                Map.withoutKeys
                    (Map.filter (waits hosted) (hostedKels hosted))
                    known
        unless (Map.null unknown) $ do
            now <- clock
            withImmediateTransaction conn $
                forM_ (Map.keys unknown) (arrived conn now)
        lock <- newMVar ()
        var <- newTVarIO state
        pure
            MemberKels
                { mksConn = conn
                , mksLock = lock
                , mksWaiting = waiting
                , mksRules = rules
                , mksClock = clock
                , mksState = var
                }

-- | A row of @group_since@; its group must be here.
cameFrom
    :: Map Text Chain -> (Text, Text) -> Either String (Text, Address)
cameFrom chains (g, a) = do
    unless (Map.member g chains) $
        Left (T.unpack g <> ": came from another server and is not here")
    (g,) <$> first ((T.unpack g <>) . (": " <>) . T.unpack) (address a)

application :: AppRules s -> Chain -> Either String s
application rules chain =
    first refused $ snd <$> replayChain rules chain
  where
    refused (d, r) =
        T.unpack d <> ": the application refuses it, " <> show r

-- | Close the database file.
closeMemberKels :: MemberKels s -> IO ()
closeMemberKels MemberKels{mksConn} = close mksConn

{- | Submit an inception (hosted iff its prefix is not) or a
rotation (appended iff its prefix is hosted); any other event is
refused, and so is a rotation of an identity whose group is no longer
here. A refusal stores nothing. No chain changes. A newcomer to a full
'Waiting' room takes the place of who has waited there longest, and
those who have waited too long are forgotten. Who was removed from a
group adds only so much more.
-}
submitMemberEvent
    :: MemberKels s
    -> SignedEvent
    -> IO (Either KelRefusal MemberKel)
submitMemberEvent kels@MemberKels{mksConn, mksLock, mksState, mksClock, mksWaiting} se =
    withMVar mksLock $ \() -> do
        (before, apps) <- readTVarIO mksState
        now <- mksClock
        old <-
            Set.fromList . map fromOnly
                <$> query
                    mksConn
                    "SELECT prefix FROM waiting_since WHERE time < ?"
                    (Only (now - waitingSeconds mksWaiting))
        let gone =
                Map.keysSet
                    (Map.filter (waits before) (hostedKels before `Map.restrictKeys` old))
            hosted = before{hostedKels = hostedKels before `Map.withoutKeys` gone}
            -- Store it, forgetting who is too old and who gives way
            accept kel gives more = do
                let others =
                        hostedKels hosted `Map.withoutKeys` Set.fromList gives
                    state =
                        hosted{hostedKels = Map.insert (kelPrefix kel) kel others}
                    also conn = do
                        forM_ (Set.toList gone <> gives) $ forget conn
                        forM_ old $
                            execute conn "DELETE FROM waiting_since WHERE prefix = ?" . Only
                        when (isInception (event se)) $
                            arrived conn now (kelPrefix kel)
                        more conn
                commitWith also kels se (state, apps)
                pure (Right kel)
            plainly kel gives = accept kel gives (const (pure ()))
        case decide hosted se of
            Left r -> pure (Left r)
            Right kel -> case groupOfPerson hosted kel of
                Nothing -> do
                    order <-
                        map fromOnly
                            <$> query_
                                mksConn
                                "SELECT prefix FROM waiting_since ORDER BY time, rowid"
                    let longest = mapMaybe (`Map.lookup` hostedKels hosted) order
                        newcomer = isInception (event se)
                    case roomFor mksWaiting hosted longest newcomer kel of
                        Just gives -> plainly kel gives
                        Nothing -> pure (Left TooManyWaiting)
                Just group
                    | kelPrefix kel `elem` memberNow now group ->
                        plainly kel []
                    | otherwise -> do
                        kept <-
                            query
                                mksConn
                                "SELECT events FROM removed_history WHERE prefix = ?"
                                (Only (kelPrefix kel))
                        -- The first rotation after the removal says how long
                        -- the history was then
                        let held = length (kelEvents kel)
                            atRemoval = maybe (held - 1) fromOnly (listToMaybe kept)
                        if held - atRemoval > waitingAfterRemoval mksWaiting
                            then pure (Left TooManyAfterRemoval)
                            else accept kel [] $ \conn ->
                                execute
                                    conn
                                    "INSERT OR IGNORE INTO removed_history \
                                    \(prefix, events) VALUES (?, ?)"
                                    (kelPrefix kel, atRemoval)
  where
    memberNow now = members . groupRoster . fst . advance clockSkew now

-- | The group of an identity, if it is or was in it.
groupOfPerson :: Hosted -> MemberKel -> Maybe Group
groupOfPerson Hosted{hostedChains} kel = do
    chain <- Map.lookup (kelHome kel) hostedChains
    if Set.member (kelPrefix kel) (chainPeople chain)
        then Just (chainGroup chain)
        else Nothing

-- | Since when an identity waits.
arrived :: Connection -> Integer -> Text -> IO ()
arrived conn now pfx =
    execute
        conn
        "INSERT OR REPLACE INTO waiting_since (prefix, time) VALUES (?, ?)"
        (pfx, now)

-- | Start over the count of what one removed has added.
counted :: Connection -> Text -> IO ()
counted conn =
    execute conn "DELETE FROM removed_history WHERE prefix = ?" . Only

-- | Delete the history of an identity.
forget :: Connection -> Text -> IO ()
forget conn pfx = do
    execute
        conn
        "DELETE FROM member_kel_events WHERE prefix = ?"
        (Only pfx)
    execute conn "DELETE FROM waiting_since WHERE prefix = ?" (Only pfx)
    counted conn pfx

-- | Whether an identity never was in its group, if there is one here.
waits :: Hosted -> MemberKel -> Bool
waits Hosted{hostedChains} = \kel ->
    maybe
        True
        (Set.notMember (kelPrefix kel))
        (Map.lookup (kelHome kel) people)
  where
    people = Map.map chainPeople hostedChains

isInception :: Event -> Bool
isInception = \case
    Inception{} -> True
    _ -> False

{- | Who gives way so that there is room for one event more of this
identity, which never was in a group; 'Nothing' if there is none. A
newcomer takes the place of those who have waited longest in the same
room; who is there already takes nobody's.
-}
roomFor
    :: Waiting
    -> Hosted
    -> [MemberKel]
    -- ^ Those who wait, the longest first
    -> Bool
    -- ^ Whether this identity is new here
    -> MemberKel
    -> Maybe [Text]
roomFor Waiting{waitingForGroup, waitingElsewhere} hosted longest newcomer kel
    | over <= 0 = Just []
    | newcomer = givingWay over (filter inRoom longest)
    | otherwise = Nothing
  where
    chains = hostedChains hosted
    (limit, inRoom) = case Map.lookup (kelHome kel) chains of
        Just chain ->
            let people = chainPeople chain
            in  ( waitingForGroup
                , \k ->
                    kelHome k == kelHome kel && Set.notMember (kelPrefix k) people
                )
        Nothing ->
            (waitingElsewhere, \k -> Map.notMember (kelHome k) chains)
    over =
        1
            - limit
            + sum
                [ length (kelEvents k)
                | k <- Map.elems (hostedKels hosted)
                , inRoom k
                ]
    givingWay need waiting
        | need <= (0 :: Int) = Just []
        | otherwise = case waiting of
            [] -> Nothing
            k : more ->
                (kelPrefix k :)
                    <$> givingWay (need - length (kelEvents k)) more

{- | Admit a group action at the current time: appended to its signer's
KEL and to its group's chain, or refused with nothing stored. The
application is told what happened and judges the action's own data. An
event already in its signer's KEL with the same signatures is a retry
and answers its admission again, storing nothing.
-}
admitAction
    :: MemberKels s
    -> SignedEvent
    -> IO (Either GroupRefusal Admission)
admitAction
    kels@MemberKels{mksLock, mksRules, mksClock, mksState}
    se =
        withMVar mksLock $ \() -> do
            (hosted, apps) <- readTVarIO mksState
            case retried hosted se of
                Just answered -> pure (Right answered)
                Nothing -> do
                    now <- mksClock
                    case judged hosted apps now of
                        Left r -> pure (Left r)
                        Right (state, answered) -> do
                            commitWith addedAgain kels se state
                            pure (Right answered)
      where
        -- Who is added again adds to their history as any member does
        addedAgain conn =
            forM_ (decodeAction se) $ \a ->
                case payload a of
                    Add x -> counted conn x
                    _ -> pure ()
        judged hosted apps now = do
            Admitted
                { admittedState
                , admission
                , admittedMove
                , admittedStep
                } <-
                admit now hosted se
            let g = admittedGroup admission
                before =
                    Map.findWithDefault (appStart mksRules) g apps
            after <-
                first ApplicationRefused $
                    applyStep
                        mksRules
                        admittedMove
                        admittedStep
                        before
            pure ((admittedState, Map.insert g after apps), admission)

{- | Start a group from a copy at the current time, on the server reached
at the given address: all of it is stored, or nothing.
-}
startFrom
    :: MemberKels s
    -> Maybe Address
    -> How
    -> Copy
    -> IO (Either StoreRefusal Group)
startFrom MemberKels{mksConn, mksLock, mksRules, mksClock, mksState} here how copy =
    withMVar mksLock $ \() -> do
        (hosted, apps) <- readTVarIO mksState
        now <- mksClock
        case started now hosted of
            Left r -> pure (Left r)
            Right
                (Started{startedHosted, startedChain, startedDrops, startedAdds}, app) -> do
                    uninterruptibleMask_ $ do
                        withImmediateTransaction mksConn $ do
                            forM_ startedDrops (forget mksConn)
                            forM_ (chainPeople startedChain) (counted mksConn)
                            forM_ startedAdds (insertEvent mksConn)
                            execute
                                mksConn
                                "DELETE FROM group_since WHERE group_id = ?"
                                (Only g)
                            forM_ (Map.lookup g (hostedSince startedHosted)) $ \a ->
                                execute
                                    mksConn
                                    "INSERT INTO group_since (group_id, address) \
                                    \VALUES (?, ?)"
                                    (g, addressText a)
                        atomically $
                            writeTVar mksState (startedHosted, Map.insert g app apps)
                    pure (Right (chainGroup startedChain))
  where
    g = copyGroup copy
    started now hosted = do
        s <- first CopyRefused (startGroup now here how hosted copy)
        app <-
            first (uncurry AppRefusedCopy) $
                snd <$> replayChain mksRules (startedChain s)
        pure (s, app)

-- | Why a copy is not stored.
data StoreRefusal
    = CopyRefused StartRefusal
    | -- | The application refuses the action with this digest
      AppRefusedCopy Text AppRefusal
    deriving stock (Show, Eq)

{- | The hosted KELs and chains as committed now, one consistent state
to decide and answer a read from.
-}
hostedNow :: MemberKels s -> IO Hosted
hostedNow MemberKels{mksState} = fst <$> readTVarIO mksState

-- | The hosted KEL of a prefix.
lookupMemberKel :: MemberKels s -> Text -> IO (Maybe MemberKel)
lookupMemberKel MemberKels{mksState} pfx =
    Map.lookup pfx . hostedKels . fst <$> readTVarIO mksState

-- | The chain of a group id.
lookupChain :: MemberKels s -> Text -> IO (Maybe Chain)
lookupChain MemberKels{mksState} g =
    Map.lookup g . hostedChains . fst <$> readTVarIO mksState

{- | The index of a group id, its head and tips read from one
committed state.
-}
lookupGroup :: MemberKels s -> Text -> IO (Maybe GroupIndex)
lookupGroup kels g = fmap fst <$> lookupIndexed kels g

-- | The index and the group of an id, from one committed state.
lookupIndexed
    :: MemberKels s -> Text -> IO (Maybe (GroupIndex, Group))
lookupIndexed MemberKels{mksState} g = do
    (Hosted{hostedKels, hostedChains}, _) <- readTVarIO mksState
    pure $ indexed hostedKels <$> Map.lookup g hostedChains
  where
    indexed kels chain = (groupIndex kels chain, chainGroup chain)

{- | The group and the application state of a group id, as they were
after its last action, from one committed state.
-}
lookupApplication
    :: MemberKels s -> Text -> IO (Maybe (Group, s))
lookupApplication MemberKels{mksState} g = do
    (Hosted{hostedChains}, apps) <- readTVarIO mksState
    let group = chainGroup <$> Map.lookup g hostedChains
    pure $ (,) <$> group <*> Map.lookup g apps

{- | Store an accepted event, and whatever else goes with it, and
publish the state it leads to. Called under the lock with a state
decided from the published one.
-}
commitWith
    :: (Connection -> IO ())
    -> MemberKels s
    -> SignedEvent
    -> (Hosted, Map Text s)
    -> IO ()
commitWith more MemberKels{mksConn, mksState} se state =
    -- commit and publish are one step: no asynchronous
    -- exception may leave the row on disk but not in memory
    uninterruptibleMask_ $ do
        withImmediateTransaction mksConn $ do
            more mksConn
            insertEvent mksConn se
        atomically $ writeTVar mksState state

insertEvent :: Connection -> SignedEvent -> IO ()
insertEvent conn =
    execute
        conn
        "INSERT INTO member_kel_events \
        \(prefix, sn, event_bytes, signatures, digest) \
        \VALUES (?, ?, ?, ?, ?)"
        . toRow

decide
    :: Hosted -> SignedEvent -> Either KelRefusal MemberKel
decide hosted@Hosted{hostedKels = kels} se@SignedEvent{event} = case event of
    Inception{}
        | Map.member pfx kels -> Left AlreadyHosted
        | otherwise -> host se
    Rotation{} -> do
        kel <- maybe (Left Unhosted) (`rotate` se) (Map.lookup pfx kels)
        mapM_ (Left . GroupMovedAway) (movedAway hosted (kelHome kel))
        pure kel
    other -> Left (UnexpectedEventKind (eventType other))
  where
    pfx = eventPrefix event

toRow :: SignedEvent -> Row
toRow SignedEvent{event, signatures} =
    ( eventPrefix event
    , eventSequenceNumber event
    , TE.decodeUtf8 (serializeEvent event)
    , TE.decodeUtf8
        . LBS.toStrict
        . encodingToLazyByteString
        $ encodeSignatures signatures
    , eventDigest event
    )

-- | Rebuild every stored KEL through the rule.
loadKels :: [Row] -> Either String (Map Text MemberKel)
loadKels rows =
    Map.fromList
        <$> traverse loadKel (groupBy ((==) `on` rowPrefix) rows)
  where
    rowPrefix (p, _, _, _, _) = p

loadKel :: [Row] -> Either String (Text, MemberKel)
loadKel rows = do
    ses <- traverse fromRow rows
    case ses of
        [] -> Left "empty KEL"
        e : es -> do
            kel <- either (Left . refused) Right (replayKel e es)
            pure (kelPrefix kel, kel)
  where
    refused r = "KEL " <> T.unpack pfx <> ": " <> show r
    pfx = case rows of
        (p, _, _, _, _) : _ -> p
        [] -> T.empty

-- | Decode a row; its columns must be those of the event it holds.
fromRow :: Row -> Either String SignedEvent
fromRow (pfx, sn, bytes, sigs, dg) = do
    let raw = TE.encodeUtf8 bytes
    evt <- eitherDecodeStrict raw >>= decodeEvent
    unless (serializeEvent evt == raw) $
        Left (at "event bytes are not canonical")
    unless
        ( eventPrefix evt == pfx
            && eventSequenceNumber evt == sn
            && eventDigest evt == dg
        )
        $ Left (at "row columns disagree with the event")
    ss <- eitherDecodeStrict (TE.encodeUtf8 sigs) >>= decodeSignatures
    pure SignedEvent{event = evt, signatures = ss}
  where
    at msg = T.unpack pfx <> " sn " <> show sn <> ": " <> msg
