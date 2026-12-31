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
@group_since@, @group_waits@, @waiting_since@, @removed_history@,
@server_key@, @last_answer@ and @group_checkpoint@: prefix, sequence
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
had last moved it to by then. A group this server does not serve yet has
a row in @group_waits@: the address it waits for the admins at. The latest
checkpoint its admins have signed for is in @group_checkpoint@, beside the
history, which stays whole. Member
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
    , withRules
    , submitMemberEvent
    , lookupMemberKel
    , admitAction
    , deliverAction
    , startFrom
    , startOver
    , holdOut
    , heldOut
    , StoreRefusal (..)
    , ownKey
    , hostedNow
    , sayNow
    , lookupChain
    , lookupGroup
    , lookupIndexed
    , lookupApplication
    ) where

import Control.Concurrent.MVar (MVar, newMVar, withMVar)
import Control.Concurrent.STM
    ( TVar
    , atomically
    , modifyTVar'
    , newTVarIO
    , readTVarIO
    , writeTVar
    )
import Control.Exception (bracketOnError, uninterruptibleMask_)
import Control.Monad (forM, forM_, guard, unless, when)
import Data.Aeson (eitherDecodeStrict)
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Bifunctor (first)
import Data.ByteString.Lazy qualified as LBS
import Data.Either (partitionEithers)
import Data.Foldable (for_)
import Data.Function (on)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (groupBy, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust, listToMaybe, mapMaybe)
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
import KelGroups.Checkpoint
    ( Checkpoint (..)
    , Unfit (..)
    , canonicalJson
    , decodeCheckpoint
    , encodeCheckpoint
    , fits
    )
import KelGroups.Copy
    ( Copy (..)
    , How (Over)
    , StartRefusal
    , Started (..)
    , copyOf
    , putAway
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
    , Move (..)
    , Payload (..)
    , Roster (..)
    , actionDigest
    , admit
    , advance
    , asksForRules
    , chainActions
    , chainGroup
    , chainPeople
    , decodeAction
    , emptyGroup
    , groupIndex
    , head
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
    , newerKindReason
    , replayKel
    , rotate
    )
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Codec
    ( decodeEvent
    , decodeSignatures
    , encodeSignatures
    )
import KelGroups.Replay (applyStep, replayChain)
import KelGroups.Said (Answer (..), Said, say)
import KelGroups.ServerKey
    ( ServerKey
    , ServerSigner
    , newSigner
    , signerFrom
    , signerKey
    , signerSeed
    )
import Keri.Crypto.SAID (verifySaid)
import Keri.Event
    ( Event (..)
    , eventDigest
    , eventPrefix
    , eventSequenceNumber
    , eventType
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))
import Numeric.Natural (Natural)
import Prelude hiding (head)

{- | The hosted member KELs, the group chains derived from them and the
application state of each group.
-}
data MemberKels s = MemberKels
    { mksConn :: Connection
    , mksLock :: MVar ()
    -- ^ Serializes submissions and admissions: decide, insert, publish
    , mksWaiting :: Waiting
    , mksRules :: AppRules s
    , mksHas :: Natural -> Bool
    -- ^ The versions of the application's rules that are here
    , mksClock :: IO Integer
    -- ^ The current time in seconds
    , mksSigner :: ServerSigner
    -- ^ What it signs its answers with
    , mksSaidAt :: IORef Integer
    {- ^ The time of the latest answer, also from before a restart: one after
    it never has an earlier time, whatever the clock does. Used under the
    lock
    -}
    , mksState :: TVar (Hosted, Map Text s)
    -- ^ KELs, chains and application states, as committed
    , mksPoints :: TVar (Map Text Checkpoint)
    -- ^ The latest checkpoint held out of each group, as committed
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
openMemberKels = openMemberKelsWith newSigner publicWaiting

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

{- | The same, with other limits, and with what gives the server its key when
the file holds none.
-}
openMemberKelsWith
    :: IO ServerSigner
    -> Waiting
    -> AppRules s
    -> IO Integer
    -> FilePath
    -> IO (MemberKels s)
openMemberKelsWith firstKey waiting rules clock path =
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
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS server_key \
            \( one INTEGER PRIMARY KEY CHECK (one = 1) \
            \, seed BLOB NOT NULL \
            \)"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS last_answer \
            \( one INTEGER PRIMARY KEY CHECK (one = 1) \
            \, time INTEGER NOT NULL \
            \)"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS group_waits \
            \( group_id TEXT PRIMARY KEY \
            \, address TEXT NOT NULL \
            \, had_left INTEGER NOT NULL \
            \)"
        execute_
            conn
            "CREATE TABLE IF NOT EXISTS group_checkpoint \
            \( group_id TEXT PRIMARY KEY \
            \, checkpoint TEXT NOT NULL \
            \)"
        signer <- keptSigner conn firstKey
        shown <-
            query_ conn "SELECT group_id, checkpoint FROM group_checkpoint"
        came <-
            query_ conn "SELECT group_id, address FROM group_since"
        expected <-
            query_ conn "SELECT group_id, address FROM group_waits"
        departed <-
            Set.fromList . map fromOnly
                <$> query_
                    conn
                    "SELECT group_id FROM group_waits WHERE had_left = 1"
        rows <-
            query_
                conn
                "SELECT prefix, sn, event_bytes, signatures, digest \
                \FROM member_kel_events ORDER BY prefix, sn"
        (state, points) <-
            either
                (fail . ("member KEL store refuses to open: " <>))
                pure
                $ do
                    kels <- loadKels rows
                    chains <- rebuildChains kels
                    since <- Map.fromList <$> traverse (cameFrom chains) came
                    waited <-
                        Map.fromList <$> traverse (cameFrom chains) expected
                    apps <- traverse (application rules) chains
                    -- one that is not of this history any more is no loss: the
                    -- history is here, and the admins can make another
                    let points = Map.fromList (mapMaybe (checkpointRow kels chains) shown)
                    pure
                        (
                            ( Hosted
                                { hostedKels = kels
                                , hostedChains = chains
                                , hostedSince = since
                                , hostedWaits = waited
                                , hostedLeft = departed
                                }
                            , apps
                            )
                        , points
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
        out <- newTVarIO points
        answered <- query_ conn "SELECT time FROM last_answer"
        said <- newIORef (maybe 0 fromOnly (listToMaybe answered))
        pure
            MemberKels
                { mksConn = conn
                , mksLock = lock
                , mksWaiting = waiting
                , mksRules = rules
                , mksHas = const True
                , mksClock = clock
                , mksSigner = signer
                , mksSaidAt = said
                , mksState = var
                , mksPoints = out
                }

{- | The same, for an application that has these versions of its rules and no
other. An action that asks for one it has not is refused, as 'RulesNotHere': a
group brought to rules that nobody has could not be read any more, nor brought
back. What a file or a copy holds already is not judged by it.
-}
withRules :: (Natural -> Bool) -> MemberKels s -> MemberKels s
withRules has kels = kels{mksHas = has}

-- | The server's key as the file holds it, or a first one, kept there.
keptSigner :: Connection -> IO ServerSigner -> IO ServerSigner
keptSigner conn firstKey = do
    kept <- query_ conn "SELECT seed FROM server_key"
    case kept of
        Only seed : _ ->
            either
                (fail . ("member KEL store: the server's key: " <>))
                pure
                (signerFrom seed)
        [] -> do
            signer <- firstKey
            execute
                conn
                "INSERT INTO server_key (one, seed) VALUES (1, ?)"
                (Only (signerSeed signer))
            pure signer

-- | A row of @group_since@; its group must be here.
cameFrom
    :: Map Text Chain -> (Text, Text) -> Either String (Text, Address)
cameFrom chains (g, a) = do
    unless (Map.member g chains) $
        Left (T.unpack g <> ": came from another server and is not here")
    (g,) <$> first ((T.unpack g <>) . (": " <>) . T.unpack) (address a)

-- | A row of @group_checkpoint@, if it can be held out.
checkpointRow
    :: Map Text MemberKel
    -> Map Text Chain
    -> (Text, Text)
    -> Maybe (Text, Checkpoint)
checkpointRow kels chains (g, bytes) = do
    c <-
        rightToMaybe
            (eitherDecodeStrict (TE.encodeUtf8 bytes) >>= decodeCheckpoint)
    chain <- Map.lookup g chains
    rightToMaybe (fits kels chain c)
    pure (g, c)
  where
    rightToMaybe = either (const Nothing) Just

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
                    | kelPrefix kel `elem` membersNow hosted now (kelHome kel) group ->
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
    -- while a group is waited for its time does not run
    membersNow hosted now home group =
        members . groupRoster $
            if Map.member home (hostedWaits hosted)
                then group
                else fst (advance now group)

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
admitAction kels se = fst <$> deliverAction kels se

{- | 'admitAction' with what the server says of it, signed (Lean
@Server.answer@): the group as it is with the action, or that it refuses it
and on which histories. It says nothing of what is no action of its signer:
an event that does not hold together, or that no current key of theirs
signed.
-}
deliverAction
    :: MemberKels s
    -> SignedEvent
    -> IO (Either GroupRefusal Admission, Maybe Said)
deliverAction
    kels@MemberKels{mksLock, mksRules, mksHas, mksClock, mksState}
    se =
        withMVar mksLock $ \() -> do
            (hosted, apps) <- readTVarIO mksState
            case retried hosted se of
                Just answered ->
                    (Right answered,)
                        <$> if inGroup hosted answered
                            then do
                                now <- mksClock
                                sayLast kels now hosted (admittedGroup answered)
                            else pure Nothing
                Nothing -> do
                    -- the time it is judged at is the time of the answer
                    now <- mksClock
                    case judged hosted apps now of
                        Left r -> (Left r,) <$> sayRefused kels now hosted se
                        Right (state, answered) -> do
                            let g = admittedGroup answered
                                arrives =
                                    Map.member g (hostedWaits hosted)
                                        && Map.notMember g (hostedWaits (fst state))
                                noted conn = do
                                    addedAgain conn
                                    when arrives $ stopsWaiting conn g
                            commitWith noted kels se state
                            said <-
                                sayLast kels now (fst state) (admittedGroup answered)
                            pure (Right answered, said)
      where
        -- Who has left learns nothing of the group by sending an old action
        inGroup hosted answered =
            maybe
                False
                ( elem (admittedPrefix answered)
                    . members
                    . groupRoster
                    . chainGroup
                )
                (Map.lookup (admittedGroup answered) (hostedChains hosted))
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
                admit (ownKey kels) now hosted se
            let g = admittedGroup admission
                standing = maybe emptyGroup chainGroup (Map.lookup g (hostedChains hosted))
            for_ (asksForRules standing (moved admittedMove)) $ \asked ->
                unless (mksHas asked) $ Left (RulesNotHere asked)
            let before =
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
startFrom kels here how = startWith kels here how Nothing

{- | Start a group over, on the server reached at the given address, from the
history its admins are to choose: what is here of the group is put away, once
it was handed over to be kept, and the server waits for the admins to say that
the group comes. Nothing goes where the copy is refused or keeping fails.
-}
startOver
    :: MemberKels s
    -> Address
    -> (Copy -> IO ())
    -> Copy
    -> IO (Either StoreRefusal Group)
startOver kels here keep = startWith kels (Just here) Over (Just keep)

startWith
    :: MemberKels s
    -> Maybe Address
    -> How
    -> Maybe (Copy -> IO ())
    -> Copy
    -> IO (Either StoreRefusal Group)
startWith kels@MemberKels{mksConn, mksLock, mksRules, mksClock, mksState, mksPoints} here how keep copy =
    withMVar mksLock $ \() -> do
        (held, apps) <- readTVarIO mksState
        now <- mksClock
        let (hosted, gone)
                | isJust keep = putAway g held
                | otherwise = (held, [])
        case started now hosted of
            Left r -> pure (Left r)
            Right
                (Started{startedHosted, startedChain, startedDrops, startedAdds}, app) -> do
                    forM_ keep $ \kept -> mapM_ kept (copyOf held g)
                    uninterruptibleMask_ $ do
                        withImmediateTransaction mksConn $ do
                            forM_ (gone <> startedDrops) (forget mksConn)
                            unless (null keep) $
                                execute
                                    mksConn
                                    "DELETE FROM group_checkpoint WHERE group_id = ?"
                                    (Only g)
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
                            stopsWaiting mksConn g
                            forM_ (Map.lookup g (hostedWaits startedHosted)) $ \a ->
                                execute
                                    mksConn
                                    "INSERT INTO group_waits \
                                    \(group_id, address, had_left) \
                                    \VALUES (?, ?, ?)"
                                    ( g
                                    , addressText a
                                    , Set.member g (hostedLeft startedHosted)
                                    )
                        atomically $ do
                            writeTVar mksState (startedHosted, Map.insert g app apps)
                            unless (null keep) $ modifyTVar' mksPoints (Map.delete g)
                    pure (Right (chainGroup startedChain))
  where
    g = copyGroup copy
    started now hosted = do
        s <-
            first CopyRefused $
                startGroup (ownKey kels) now here how hosted copy
        app <-
            first (uncurry AppRefusedCopy) $
                snd <$> replayChain mksRules (startedChain s)
        pure (s, app)

{- | Hold this checkpoint out to the members of its group, instead of an earlier
one. Refused when it is not of the history here, or too few admins have signed
for it. One that is not of a later action than the one held out changes nothing.
-}
holdOut :: MemberKels s -> Text -> Checkpoint -> IO (Either Unfit ())
holdOut MemberKels{mksConn, mksLock, mksState, mksPoints} g c =
    withMVar mksLock $ \() -> do
        (Hosted{hostedKels, hostedChains}, _) <- readTVarIO mksState
        points <- readTVarIO mksPoints
        case (Map.lookup g hostedChains, Map.lookup g points) of
            (Nothing, _) -> pure (Left NotOfThisHistory)
            (Just chain, before) -> case fits hostedKels chain c of
                Left why -> pure (Left why)
                Right ()
                    | any ((>= pointCount c) . pointCount) before -> pure (Right ())
                    | otherwise -> do
                        uninterruptibleMask_ $ do
                            withImmediateTransaction mksConn $
                                execute
                                    mksConn
                                    "INSERT OR REPLACE INTO group_checkpoint \
                                    \(group_id, checkpoint) VALUES (?, ?)"
                                    ( g
                                    , TE.decodeUtf8 (canonicalJson (encodeCheckpoint c))
                                    )
                            atomically $ writeTVar mksPoints (Map.insert g c points)
                        pure (Right ())

-- | The latest checkpoint held out of a group.
heldOut :: MemberKels s -> Text -> IO (Maybe Checkpoint)
heldOut MemberKels{mksPoints} g = Map.lookup g <$> readTVarIO mksPoints

-- | Forget the address a group was waited for at.
stopsWaiting :: Connection -> Text -> IO ()
stopsWaiting conn =
    execute conn "DELETE FROM group_waits WHERE group_id = ?" . Only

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

-- | The key this server signs its answers with.
ownKey :: MemberKels s -> ServerKey
ownKey = signerKey . mksSigner

{- | The state as committed now, and what the server says of a group in it,
signed: nothing for one that is not here. Under the lock, so that no answer
has a time at which the group already had more.
-}
sayNow :: MemberKels s -> Text -> IO (Hosted, Maybe Said)
sayNow kels@MemberKels{mksLock, mksClock, mksState} g =
    withMVar mksLock $ \() -> do
        hosted <- fst <$> readTVarIO mksState
        now <- mksClock
        (hosted,) <$> sayLast kels now hosted g

-- | Lean @Server.tells@. Called under the lock.
sayLast
    :: MemberKels s -> Integer -> Hosted -> Text -> IO (Maybe Said)
sayLast kels now Hosted{hostedChains} g =
    forM (Map.lookup g hostedChains) $ \chain ->
        saying kels now $
            Last g (length (chainActions chain)) (head chain)

{- | That an action is refused. The last action of the group is told only to
who is in it. Called under the lock.
-}
sayRefused
    :: MemberKels s -> Integer -> Hosted -> SignedEvent -> IO (Maybe Said)
sayRefused kels now Hosted{hostedKels, hostedChains} se@SignedEvent{event} =
    forM theirs $ \(a, kel) -> do
        let told = do
                chain <- Map.lookup (gid a) hostedChains
                guard (signer a `elem` members (groupRoster (chainGroup chain)))
                pure (head chain)
        saying kels now $ Refused (actionDigest a) told (Kel.tip kel)
  where
    theirs = do
        a <- either (const Nothing) Just (decodeAction se)
        kel <- Map.lookup (signer a) hostedKels
        guard (verifySaid event)
        guard $
            any
                (Kel.signedByCurrentKey kel (serializeEvent event) . snd)
                (signatures se)
        pure (a, kel)

{- | Sign an answer decided at a time. When the clock was put back since the
latest answer it has the time of that one, which is kept in the file before
the answer is given: an honest server is never caught between two answers.
Called under the lock.
-}
saying :: MemberKels s -> Integer -> (Integer -> Answer) -> IO Said
saying MemberKels{mksConn, mksSigner, mksSaidAt} now answer = do
    latest <- readIORef mksSaidAt
    when (now > latest) $ do
        execute
            mksConn
            "INSERT OR REPLACE INTO last_answer (one, time) VALUES (1, ?)"
            (Only now)
        writeIORef mksSaidAt now
    pure (say mksSigner (answer (max now latest)))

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

{- | Rebuild every stored KEL through the rule. A history that is only newer
does not hide a fault in another one: the fault is what is said.
-}
loadKels :: [Row] -> Either String (Map Text MemberKel)
loadKels rows =
    case partitionEithers (map loadKel (groupBy ((==) `on` rowPrefix) rows)) of
        (unread, kels) -> case sortOn fst unread of
            (_, why) : _ -> Left why
            [] -> Right (Map.fromList kels)
  where
    rowPrefix (p, _, _, _, _) = p

-- | A history, or whether it is only newer and why it was not read.
loadKel :: [Row] -> Either (Bool, String) (Text, MemberKel)
loadKel rows = do
    ses <- traverse (first (False,) . fromRow) rows
    case ses of
        [] -> Left (False, "empty KEL")
        e : es -> do
            kel <- either (Left . refused) Right (replayKel e es)
            pure (kelPrefix kel, kel)
  where
    refused r = (r == NewerKind, "KEL " <> T.unpack pfx <> ": " <> why r)
    why = \case
        NewerKind -> T.unpack newerKindReason
        r -> show r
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
