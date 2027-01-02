{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : KelGroups.Kel.Store
Description : Member KELs and group chains in the server database
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The hosted member KELs, one row per event in the
@member_kel_events@ table of the server database file, which this
store opens and closes itself: prefix, sequence
number, canonical event bytes, indexed signatures and digest,
unique on (prefix, sequence number). Group actions are interaction
rows of those KELs. What the groups have come to is kept beside them
("KelGroups.Kel.Disk") and follows from them. It reads no other table the file
holds, but @group_since@, @group_waits@, @waiting_since@, @removed_history@,
@server_key@, @last_answer@ and @group_checkpoint@.

The store works from the disk. To take an action or to answer a read it reads
what the group has come to, never its history; the groups used last stay in
memory, no more than 'inMemory' of them. So the memory it needs grows neither
with the age of the groups nor with how many they are.

Opening goes on from what is kept, when that is of the histories that are
there and this program kept it. Otherwise, and when opened 'Checking', every stored KEL
is checked again with the KERI rule of "KelGroups.Kel", every chain is rebuilt
with "KelGroups.Group", a group at a time, the application is replayed over it,
and opening is refused on a violation. A database holding group actions from before
actions carried a time is refused: there is no migration. A group that came from
another server also has a row in @group_since@: the address its admins
had last moved it to by then. A group this server does not serve yet has
a row in @group_waits@: the address it waits for the admins at. The latest
checkpoint its admins have signed for is in @group_checkpoint@, beside the
history, which stays whole. Member
events and group actions are decided against the state as committed
and persisted under one lock: a refusal writes nothing, an
acceptance is one SQLite transaction, with the event and what it leads to, and
the state in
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
    , Opening (..)
    , Waiting (..)
    , publicWaiting
    , inMemory
    , closeMemberKels
    , withRules
    , submitMemberEvent
    , admitAction
    , deliverAction
    , startFrom
    , startOver
    , holdOut
    , heldOut
    , StoreRefusal (..)
    , ownKey

      -- * What a group has come to
    , groupNow
    , asOfNow
    , personNow
    , sayNow
    , lookupGroup
    , lookupIndexed
    , lookupApplication

      -- * Histories, read from the disk
    , Range (..)
    , newsAfter
    , pieceNow
    , keysNow
    , eachOf
    , lookupMemberKel
    , lookupChain
    , hostedWhole
    , keptWrongly
    ) where

import Control.Concurrent.MVar (MVar, newMVar, withMVar)
import Control.Concurrent.STM
    ( STM
    , TVar
    , atomically
    , modifyTVar'
    , newTVarIO
    , readTVar
    , writeTVar
    )
import Control.Exception
    ( bracketOnError
    , uninterruptibleMask_
    )
import Control.Monad (forM, forM_, guard, unless, when)
import Data.Aeson (FromJSON, ToJSON, eitherDecodeStrict, toJSON)
import Data.Aeson.Types (parseEither, parseJSON)
import Data.Bifunctor (first)
import Data.Foldable (for_)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (minimumBy)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe)
import Data.Ord (comparing)
import Data.Set (Set)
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
import KelGroups.Address (Address, addressText)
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
    , chainCount
    , chainGroup
    , chainPeople
    , decodeAction
    , emptyGroup
    , groupIndex
    , head
    , movedAway
    , retriedAs
    )
import KelGroups.Kel
    ( KelRefusal (..)
    , MemberKel
    , host
    , kelHome
    , kelPrefix
    , rotate
    )
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Disk
    ( Here (..)
    , Range (..)
    , Written (..)
    , actionAt
    , agrees
    , createTables
    , differs
    , forgetMember
    , homeOf
    , homes
    , insertEvent
    , keyChanges
    , newsAfter
    , pieceAfter
    , readEvent
    , readHere
    , readMember
    , readRange
    , readWhole
    , rebuild
    , resting
    , writeAction
    , writeMember
    , writeWhole
    )
import KelGroups.Pieces (KeyTold)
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
    , eventPrefix
    , eventSequenceNumber
    , eventType
    )
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))
import Numeric.Natural (Natural)
import Prelude hiding (head)

{- | The hosted member KELs, the groups they make and the application state of
each group.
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
    , mksWritten :: Written s
    -- ^ How the state of the application is kept
    , mksHere :: TVar (Int, Map Text (Int, Here s))
    {- ^ The groups used last, as committed, each with when it was used, in
    uses. Written under the lock
    -}
    }

-- | How many groups stay in memory.
inMemory :: Int
inMemory = 32

{- | What opening does with what is kept beside the histories, by a program that
calls itself so. Another one may read the same histories otherwise, so what it
kept is made again: the name must change with every build that could.
-}
data Opening
    = -- | Go on from what this program kept, if it is of these histories
      GoingOn Text
    | -- | Check every history from its first event, and make it again
      Checking Text
    deriving stock (Show, Eq)

{- | Open the database file, create its tables if absent, and go on from what
the groups had come to; where that is not kept, or 'Checking', re-check each
stored KEL with the KERI rule, rebuild
every group chain with the admission conditions and replay the
application over it. Fails, with the file closed and as it was, if any stored KEL
breaks the rule, any chain is not one line of admissible actions from
its genesis, or the application refuses one of them.
-}
openMemberKels
    :: (ToJSON s, FromJSON s)
    => Opening
    -> AppRules s
    -> IO Integer
    -> FilePath
    -> IO (MemberKels s)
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
    :: (ToJSON s, FromJSON s)
    => IO ServerSigner
    -> Waiting
    -> Opening
    -> AppRules s
    -> IO Integer
    -> FilePath
    -> IO (MemberKels s)
openMemberKelsWith firstKey waiting opening rules clock path =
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
        createTables conn
        signer <- keptSigner conn firstKey
        let codec = Written{written = toJSON, unwritten = parseEither parseJSON}
            refuses = fail . ("member KEL store refuses to open: " <>)
        (program, right) <- case opening of
            GoingOn p -> (p,) <$> agrees conn p
            Checking p -> pure (p, False)
        unless right $
            withImmediateTransaction conn $
                rebuild conn program rules codec >>= either refuses pure
        astray <-
            query_
                conn
                "SELECT group_id FROM group_since WHERE group_id NOT IN \
                \(SELECT group_id FROM group_now) UNION ALL \
                \SELECT group_id FROM group_waits WHERE group_id NOT IN \
                \(SELECT group_id FROM group_now)"
        forM_ astray $ \(Only g) ->
            refuses (T.unpack g <> ": came from another server and is not here")
        unknown <-
            query_
                conn
                "SELECT prefix FROM identity_now WHERE joined IS NULL \
                \AND prefix NOT IN (SELECT prefix FROM waiting_since)"
        unless (null unknown) $ do
            now <- clock
            withImmediateTransaction conn $
                forM_ unknown (arrived conn now . fromOnly)
        lock <- newMVar ()
        here <- newTVarIO (0, Map.empty)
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
                , mksWritten = codec
                , mksHere = here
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

-- --------------------------------------------------------
-- What is in memory
-- --------------------------------------------------------

{- | A group as committed, from memory or else from the disk. Called under the
lock. Of an identifier that is no group here only those who are for it are
found, and they do not stay in memory.
-}
hereOf :: MemberKels s -> Text -> IO (Here s)
hereOf kels@MemberKels{mksConn, mksWritten} g =
    inUse kels g >>= \case
        Just here -> pure here
        Nothing -> do
            here <- readHere mksConn mksWritten g
            atomically $ staying kels g here
            pure here

-- | The same, called without the lock.
hereNow :: MemberKels s -> Text -> IO (Here s)
hereNow kels@MemberKels{mksLock} g =
    inUse kels g >>= \case
        Just here -> pure here
        Nothing -> withMVar mksLock $ \() -> hereOf kels g

-- | A group that is in memory, which is used now.
inUse :: MemberKels s -> Text -> IO (Maybe (Here s))
inUse MemberKels{mksHere} g = atomically $ do
    (uses, groups) <- readTVar mksHere
    forM (Map.lookup g groups) $ \(_, here) -> do
        writeTVar mksHere (uses + 1, Map.insert g (uses, here) groups)
        pure here

-- | Keep a group in memory as it is now, instead of the one not used longest.
staying :: MemberKels s -> Text -> Here s -> STM ()
staying MemberKels{mksHere} g here = modifyTVar' mksHere $ \(uses, groups) ->
    let others = Map.delete g groups
        fewer
            | Map.size others < inMemory = others
            | otherwise =
                Map.delete
                    (fst (minimumBy (comparing (fst . snd)) (Map.toList others)))
                    others
    in  ( uses + 1
        , if isNothing (hereApp here)
            then others
            else Map.insert g (uses, here) fewer
        )

-- | Read these groups from the disk when they are needed again.
leaving :: MemberKels s -> [Text] -> STM ()
leaving MemberKels{mksHere} gs =
    modifyTVar' mksHere $
        fmap (`Map.withoutKeys` Set.fromList gs)

-- | One and the other, of different groups.
joined :: Hosted -> Hosted -> Hosted
joined a b =
    Hosted
        { hostedKels = Map.union (hostedKels a) (hostedKels b)
        , hostedChains = Map.union (hostedChains a) (hostedChains b)
        , hostedSince = Map.union (hostedSince a) (hostedSince b)
        , hostedWaits = Map.union (hostedWaits a) (hostedWaits b)
        , hostedLeft = Set.union (hostedLeft a) (hostedLeft b)
        }

nobody :: Hosted
nobody = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty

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
submitMemberEvent kels@MemberKels{mksConn, mksLock, mksClock, mksWaiting} se =
    withMVar mksLock $ \() -> do
        now <- mksClock
        old :: [Text] <-
            map fromOnly
                <$> query
                    mksConn
                    "SELECT prefix FROM waiting_since WHERE time < ?"
                    (Only (now - waitingSeconds mksWaiting))
        gone <- do
            never <- forM old $ \x ->
                query
                    mksConn
                    "SELECT prefix, home FROM identity_now \
                    \WHERE prefix = ? AND joined IS NULL"
                    (Only x)
            pure (Map.fromList (concat never))
        home <-
            if Map.member (eventPrefix (event se)) gone
                then pure Nothing
                else homeOf mksConn (eventPrefix (event se))
        hosted <- maybe (pure nobody) (fmap hereHosted . hereOf kels) home
        -- Store it, forgetting who is too old and who gives way
        let accept kel gives more = do
                uninterruptibleMask_ $ do
                    withImmediateTransaction mksConn $ do
                        forM_ (Map.keys gone <> map fst gives) $ forget mksConn
                        forM_ old $
                            execute mksConn "DELETE FROM waiting_since WHERE prefix = ?" . Only
                        when (isInception (event se)) $
                            arrived mksConn now (kelPrefix kel)
                        () <- more
                        insertEvent mksConn se
                        writeMember mksConn kel
                    atomically . leaving kels $
                        kelHome kel : Map.elems gone <> map snd gives
                pure (Right kel)
        case decide hosted se of
            Left r -> pure (Left r)
            Right kel -> do
                group <-
                    if isJust home
                        then pure (groupOfPerson hosted kel)
                        else pure Nothing
                case group of
                    Nothing -> do
                        room <-
                            roomFor
                                mksWaiting
                                mksConn
                                (Map.keysSet gone)
                                (isInception (event se))
                                kel
                        case room of
                            Just gives -> accept kel gives (pure ())
                            Nothing -> pure (Left TooManyWaiting)
                    Just g
                        | kelPrefix kel
                            `elem` members (groupRoster (asOf now hosted (kelHome kel) g)) ->
                            accept kel [] (pure ())
                        | otherwise -> do
                            kept <-
                                query
                                    mksConn
                                    "SELECT events FROM removed_history WHERE prefix = ?"
                                    (Only (kelPrefix kel))
                            -- The first rotation after the removal says how long
                            -- the history was then
                            let held = Kel.lastSn kel + 1
                                atRemoval = maybe (held - 1) fromOnly (listToMaybe kept)
                            if held - atRemoval > waitingAfterRemoval mksWaiting
                                then pure (Left TooManyAfterRemoval)
                                else
                                    accept kel [] $
                                        execute
                                            mksConn
                                            "INSERT OR IGNORE INTO removed_history \
                                            \(prefix, events) VALUES (?, ?)"
                                            (kelPrefix kel, atRemoval)

{- | A group at this time, and not as its last action left it: who has gone silent
since and what has taken effect is counted. While a group is waited for its time
does not run.
-}
asOf :: Integer -> Hosted -> Text -> Group -> Group
asOf now hosted g group
    | Map.member g (hostedWaits hosted) = group
    | otherwise = fst (advance now group)

-- | The same, by the clock of the server.
asOfNow :: MemberKels s -> Hosted -> Text -> Group -> IO Group
asOfNow MemberKels{mksClock} hosted g group = do
    now <- mksClock
    pure (asOf now hosted g group)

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
    forgetMember conn pfx
    counted conn pfx

isInception :: Event -> Bool
isInception = \case
    Inception{} -> True
    _ -> False

{- | Who gives way so that there is room for one event more of this
identity, which never was in a group, each with the group they are for;
'Nothing' if there is none. A
newcomer takes the place of those who have waited longest in the same
room; who is there already takes nobody's.
-}
roomFor
    :: Waiting
    -> Connection
    -> Set Text
    -- ^ Those who are forgotten anyhow
    -> Bool
    -- ^ Whether this identity is new here
    -> MemberKel
    -> IO (Maybe [(Text, Text)])
roomFor Waiting{waitingForGroup, waitingElsewhere} conn gone newcomer kel = do
    there <-
        query
            conn
            "SELECT 1 FROM group_now WHERE group_id = ?"
            (Only (kelHome kel))
    let (limit, room) = case there :: [Only Int] of
            _ : _ ->
                ( waitingForGroup
                , query conn (everyone <> "i.home = ?" <> order) (Only (kelHome kel))
                )
            [] ->
                ( waitingElsewhere
                , query_
                    conn
                    (everyone <> "i.home NOT IN (SELECT group_id FROM group_now)" <> order)
                )
    inRoom <-
        filter (\(x, _, _, _ :: Maybe Integer) -> Set.notMember x gone)
            <$> room
    let over = 1 - limit + sum [n | (_, _, n, _) <- inRoom]
        longest = [(x, home, n) | (x, home, n, Just _) <- inRoom]
    pure $ case () of
        _
            | over <= 0 -> Just []
            | newcomer -> givingWay over longest
            | otherwise -> Nothing
  where
    everyone =
        "SELECT i.prefix, i.home, i.events, w.time FROM identity_now AS i \
        \LEFT JOIN waiting_since AS w ON w.prefix = i.prefix \
        \WHERE i.joined IS NULL AND "
    order = " ORDER BY w.time, w.rowid"
    givingWay need waiting
        | need <= (0 :: Int) = Just []
        | otherwise = case waiting of
            [] -> Nothing
            (x, home, n) : more -> ((x, home) :) <$> givingWay (need - n) more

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
    kels@MemberKels{mksConn, mksLock, mksRules, mksHas, mksClock, mksWritten}
    se =
        withMVar mksLock $ \() -> do
            home <- homeOf mksConn (eventPrefix (event se))
            own <- traverse (hereOf kels) home
            -- The rule also looks at the group it names, which a wrong action
            -- has other than its signer's, and at who is added, who may have
            -- been made for another
            others <- case action of
                Nothing -> pure []
                Just a -> do
                    added <- case payload a of
                        Add x -> homeOf mksConn x
                        _ -> pure Nothing
                    traverse (hereOf kels) . Set.toList . Set.fromList $
                        filter ((/= home) . Just) (gid a : maybe [] pure added)
            let hosted = foldr (joined . hereHosted) nobody (maybe id (:) own others)
                app = own >>= hereApp
            again <- case action of
                Just a | isJust home -> do
                    stored <-
                        readEvent mksConn (signer a) (eventSequenceNumber (event se))
                    pure (stored >>= (`retriedAs` a))
                _ -> pure Nothing
            case again of
                Just answered -> do
                    now <- mksClock
                    (Right answered,)
                        <$> if inGroup now hosted answered
                            then sayLast kels now hosted (admittedGroup answered)
                            else pure Nothing
                Nothing -> do
                    -- the time it is judged at is the time of the answer
                    now <- mksClock
                    case (,)
                        <$> judged hosted app now
                        <*> maybe (Left NoSuchGroup) Right action of
                        Left r -> (Left r,) <$> sayRefused kels now hosted se
                        Right ((after, app', answered), a) -> do
                            let g = admittedGroup answered
                                arrives =
                                    Map.member g (hostedWaits hosted)
                                        && Map.notMember g (hostedWaits after)
                            rested <- either fail pure (resting g a after)
                            uninterruptibleMask_ $ do
                                withImmediateTransaction mksConn $ do
                                    addedAgain a
                                    when arrives $ stopsWaiting mksConn g
                                    insertEvent mksConn se
                                    writeAction mksConn mksWritten g a after app'
                                atomically $
                                    staying
                                        kels
                                        g
                                        Here
                                            { hereHosted = rested
                                            , hereApp = Just app'
                                            , herePoint = own >>= herePoint
                                            }
                            said <- sayLast kels now after g
                            pure (Right answered, said)
      where
        action = either (const Nothing) Just (decodeAction se)
        -- Who has left learns nothing of the group by sending an old action
        inGroup now hosted answered =
            maybe
                False
                ( elem (admittedPrefix answered)
                    . members
                    . groupRoster
                    . asOf now hosted (admittedGroup answered)
                    . chainGroup
                )
                (Map.lookup (admittedGroup answered) (hostedChains hosted))
        -- Who is added again adds to their history as any member does
        addedAgain a = case payload a of
            Add x -> counted mksConn x
            _ -> pure ()
        judged hosted app now = do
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
            after <-
                first ApplicationRefused $
                    applyStep
                        mksRules
                        admittedMove
                        admittedStep
                        (fromMaybe (appStart mksRules) app)
            pure (admittedState, after, admission)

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
startWith kels@MemberKels{mksConn, mksLock, mksRules, mksClock, mksWritten} here how keep copy =
    withMVar mksLock $ \() -> do
        held <- readWhole mksConn g >>= either fail pure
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
                            writeWhole mksConn mksWritten g startedHosted (Just app)
                        atomically $ leaving kels [g]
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
holdOut kels@MemberKels{mksConn, mksLock} g c = do
    held <- heldOut kels g
    Here{hereHosted = now} <- hereNow kels g
    case Map.lookup g (hostedChains now) of
        Nothing -> pure (Left NotOfThisHistory)
        Just _ | held == Just c -> pure (Right ())
        Just _ -> do
            -- The history only grows, so what is said of it holds also when it
            -- was read before the lock. One that names another action than the
            -- history has in that place needs no history to be refused
            there <- withMVar mksLock (\() -> actionAt mksConn g (pointCount c))
            if there /= Just (pointHead c)
                then pure (Left NotOfThisHistory)
                else do
                    whole <-
                        withMVar mksLock (\() -> readWhole mksConn g) >>= either fail pure
                    case Map.lookup g (hostedChains whole) of
                        Nothing -> pure (Left NotOfThisHistory)
                        Just all' -> case fits (hostedKels whole) all' c of
                            Left why -> pure (Left why)
                            Right () -> withMVar mksLock $ \() -> Right <$> put
  where
    put = do
        before <- hereOf kels g
        unless (any ((>= pointCount c) . snd) (herePoint before)) $
            uninterruptibleMask_ $ do
                withImmediateTransaction mksConn $
                    execute
                        mksConn
                        "INSERT OR REPLACE INTO group_checkpoint \
                        \(group_id, checkpoint) VALUES (?, ?)"
                        ( g
                        , TE.decodeUtf8 (canonicalJson (encodeCheckpoint c))
                        )
                atomically $
                    staying kels g before{herePoint = Just (pointHead c, pointCount c)}

-- | The latest checkpoint held out of a group.
heldOut :: MemberKels s -> Text -> IO (Maybe Checkpoint)
heldOut MemberKels{mksConn, mksLock} g = withMVar mksLock $ \() -> do
    found <-
        query
            mksConn
            "SELECT checkpoint FROM group_checkpoint WHERE group_id = ?"
            (Only g)
    pure $
        listToMaybe
            [ c
            | Only bytes <- found
            , Right c <-
                [eitherDecodeStrict (TE.encodeUtf8 bytes) >>= decodeCheckpoint]
            ]

-- | Everybody who ever was in a group.
peopleHere :: Hosted -> Chain -> [MemberKel]
peopleHere Hosted{hostedKels} chain =
    Map.elems (Map.restrictKeys hostedKels (chainPeople chain))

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

{- | A group and who is for it as committed now, one consistent state
to decide and answer a read from. The histories are not in it: what it says of
one is where it stands.
-}
groupNow :: MemberKels s -> Text -> IO Hosted
groupNow kels g = hereHosted <$> hereNow kels g

{- | The group that an identity is for and who is for it, as 'groupNow' has
them; nothing when the identity is not here.
-}
personNow :: MemberKels s -> Text -> IO Hosted
personNow kels@MemberKels{mksConn, mksLock} pfx =
    withMVar mksLock $ \() ->
        homeOf mksConn pfx
            >>= maybe (pure nobody) (fmap hereHosted . hereOf kels)

-- | The key this server signs its answers with.
ownKey :: MemberKels s -> ServerKey
ownKey = signerKey . mksSigner

{- | A group as committed now ('groupNow'), the action of the checkpoint held
out of it, and what the server says of it,
signed: nothing for one that is not here. Under the lock, so that no answer
has a time at which the group already had more.
-}
sayNow :: MemberKels s -> Text -> IO (Hosted, Maybe Text, Maybe Said)
sayNow kels@MemberKels{mksLock, mksClock} g =
    withMVar mksLock $ \() -> do
        Here{hereHosted, herePoint} <- hereOf kels g
        now <- mksClock
        (hereHosted,fst <$> herePoint,) <$> sayLast kels now hereHosted g

-- | Lean @Server.tells@. Called under the lock.
sayLast
    :: MemberKels s -> Integer -> Hosted -> Text -> IO (Maybe Said)
sayLast kels now Hosted{hostedChains} g =
    forM (Map.lookup g hostedChains) $ \chain ->
        saying kels now $
            Last g (chainCount chain) (head chain)

{- | That an action is refused. The last action of the group is told only to
who is in it. Called under the lock.
-}
sayRefused
    :: MemberKels s -> Integer -> Hosted -> SignedEvent -> IO (Maybe Said)
sayRefused kels now hosted@Hosted{hostedKels, hostedChains} se@SignedEvent{event} =
    forM theirs $ \(a, kel) -> do
        let told = do
                chain <- Map.lookup (gid a) hostedChains
                guard
                    ( signer a
                        `elem` members (groupRoster (asOf now hosted (gid a) (chainGroup chain)))
                    )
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

{- | The index of a group id, its head and tips read from one
committed state.
-}
lookupGroup :: MemberKels s -> Text -> IO (Maybe GroupIndex)
lookupGroup kels g = fmap fst <$> lookupIndexed kels g

-- | The index and the group of an id, from one committed state.
lookupIndexed
    :: MemberKels s -> Text -> IO (Maybe (GroupIndex, Group))
lookupIndexed kels g = do
    Hosted{hostedKels, hostedChains} <- groupNow kels g
    pure $ indexed hostedKels <$> Map.lookup g hostedChains
  where
    indexed people chain = (groupIndex people chain, chainGroup chain)

{- | The group and the application state of a group id, as they were
after its last action, from one committed state.
-}
lookupApplication
    :: MemberKels s -> Text -> IO (Maybe (Group, s))
lookupApplication kels g = do
    Here{hereHosted = Hosted{hostedChains}, hereApp} <- hereNow kels g
    pure $ (,) . chainGroup <$> Map.lookup g hostedChains <*> hereApp

-- --------------------------------------------------------
-- Histories, read from the disk
-- --------------------------------------------------------

{- | The next actions of a group, no more than this many, for who has of its
histories the events up to these numbers: the last of them and where the
events are. Nothing when no more than that are left. Of the group as it was
when this state of it was read.
-}
pieceNow
    :: MemberKels s
    -> Hosted
    -> Text
    -> Map Text Integer
    -> Int
    -> IO (Maybe (Text, [Range]))
pieceNow MemberKels{mksConn, mksLock} hosted g have most =
    case Map.lookup g (hostedChains hosted) of
        Nothing -> pure Nothing
        Just chain -> withMVar mksLock $ \() ->
            pieceAfter
                mksConn
                g
                (chainCount chain)
                (peopleHere hosted chain)
                have
                most

-- | Every change of key of that group, as it is told to this member.
keysNow :: MemberKels s -> Hosted -> Text -> Text -> IO [KeyTold]
keysNow MemberKels{mksConn, mksLock} hosted g who =
    case Map.lookup g (hostedChains hosted) of
        Nothing -> pure []
        Just chain -> withMVar mksLock $ \() ->
            keyChanges mksConn g (chainCount chain) who

{- | Hand over these events in order, some at a time: the number of each, how it
is written and its signatures. Fails when one is no longer here: its group was put
away meanwhile.
-}
eachOf
    :: MemberKels s -> Range -> ([(Int, Text, Text)] -> IO ()) -> IO ()
eachOf MemberKels{mksConn, mksLock} range act = go range
  where
    go r@Range{rangeOf, rangeAfter, rangeUpTo}
        | rangeAfter >= rangeUpTo = pure ()
        | otherwise = do
            some <- withMVar mksLock $ \() -> readRange mksConn atOnce r
            when (length some < min atOnce (rangeUpTo - rangeAfter)) $
                fail (T.unpack rangeOf <> ": its history is not here any more")
            act some
            go r{rangeAfter = rangeAfter + length some}
    atOnce = 200

-- | The hosted KEL of a prefix, whole.
lookupMemberKel :: MemberKels s -> Text -> IO (Maybe MemberKel)
lookupMemberKel MemberKels{mksConn, mksLock} pfx =
    withMVar mksLock $ \() -> readMember mksConn pfx

-- | The chain of a group id, whole.
lookupChain :: MemberKels s -> Text -> IO (Maybe Chain)
lookupChain MemberKels{mksConn, mksLock} g =
    withMVar mksLock $ \() ->
        either fail (pure . Map.lookup g . hostedChains)
            =<< readWhole mksConn g

{- | Everything that is here with its whole history, each event judged again. It
takes the memory and the time that the server itself does without.
-}
hostedWhole :: MemberKels s -> IO Hosted
hostedWhole MemberKels{mksConn, mksLock} =
    withMVar mksLock $ \() -> do
        each <- homes mksConn >>= traverse (readWhole mksConn)
        either fail (pure . foldr joined nobody) (sequence each)

{- | The groups of which something else is kept than what follows from their
histories: none, unless this program is wrong.
-}
keptWrongly :: MemberKels s -> IO [Text]
keptWrongly MemberKels{mksConn, mksLock, mksRules, mksWritten} =
    withMVar mksLock $ \() -> differs mksConn mksRules mksWritten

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
