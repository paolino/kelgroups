{- |
Module      : InterruptionSpec
Description : An admission stopped at named points
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

An admission that writes two rows, stopped at points that are named
and not timed: by killing the program, and by an asynchronous
exception. The action adds somebody who was removed before, so it
stores the action and starts over the count of what they have added.

The server has nothing for this. The program is held where the test
wants it by what the test itself gives the store (its clock) and by
a trigger in the test's own database file that does not let a
statement end.
-}
module InterruptionSpec (spec) where

import Control.Concurrent (forkFinally, killThread, threadDelay)
import Control.Concurrent.MVar
    ( newEmptyMVar
    , putMVar
    , takeMVar
    , tryReadMVar
    )
import Control.Exception
    ( AsyncException (ThreadKilled)
    , SomeException
    , finally
    , fromException
    )
import Control.Monad (forever, unless, when, (>=>))
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.Text (Text)
import Database.SQLite.Simple
    ( Only (..)
    , Query (..)
    , execute
    , execute_
    , query
    , withConnection
    )
import GroupFixtures
    ( actWith
    , actionAnchor
    , genMember
    , genMemberOf
    , genesisOf
    , groupOf
    , memberPayload
    , testTime
    )
import KelGroups.App (noApp)
import KelGroups.Group qualified as Group
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Store
    ( MemberKels
    , admitAction
    , closeMemberKels
    , lookupChain
    , lookupMemberKel
    , openMemberKels
    , submitMemberEvent
    )
import Keri.Event (eventDigest)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures (Chain (..))
import MemberKelStoreSpec (withDb, withKels)
import System.Directory (doesFileExist, getFileSize, removeFile)
import System.Exit (ExitCode (..))
import System.Posix.Process
    ( ProcessStatus (..)
    , exitImmediately
    , forkProcess
    , getProcessStatus
    )
import System.Posix.Signals (sigKILL, signalProcess)
import System.Posix.Types (ProcessID)
import Test.Hspec
    ( Spec
    , describe
    , expectationFailure
    , it
    , shouldBe
    , shouldSatisfy
    )
import Test.QuickCheck (generate)

-- | Where the program is killed.
data Point
    = BeforeDeciding
    | BeforeTheCountIsStartedOver
    | AfterTheCountIsStartedOver
    | AfterTheActionIsStored
    | BeforeTheAnswer
    deriving stock (Show, Eq, Enum, Bounded)

pointName :: Point -> String
pointName = \case
    BeforeDeciding ->
        "before anything is decided"
    BeforeTheCountIsStartedOver ->
        "inside the transaction, before the count is started over"
    AfterTheCountIsStartedOver ->
        "inside the transaction, after the count is started over"
    AfterTheActionIsStored ->
        "inside the transaction, after the action is stored"
    BeforeTheAnswer ->
        "after the transaction, before the answer"

-- | The statement a point is reached by, if it is inside the write.
statementAt :: Point -> Maybe Text
statementAt = \case
    BeforeTheCountIsStartedOver -> Just "BEFORE DELETE ON removed_history"
    AfterTheCountIsStartedOver -> Just "AFTER DELETE ON removed_history"
    AfterTheActionIsStored -> Just "AFTER INSERT ON member_kel_events"
    BeforeDeciding -> Nothing
    BeforeTheAnswer -> Nothing

-- | What a database holds of the admission.
data Kept = Kept
    { inSignerHistory :: Bool
    , inGroupChain :: Bool
    , countStartedOver :: Bool
    }
    deriving stock (Show, Eq)

nothingKept, allKept :: Kept
nothingKept = Kept False False False
allKept = Kept True True True

-- | An admission ready to be made, in a database file.
data Ready = Ready
    { action :: SignedEvent
    , kept :: MemberKels () -> FilePath -> IO Kept
    -- ^ What the store, and its file, hold of it
    }

{- | A group of one, and somebody who was removed from it before and
is about to be added again.
-}
ready :: FilePath -> IO Ready
ready path = do
    founder <- generate genMember
    let (genesis, admin) = genesisOf founder
        gid = groupOf genesis
    other <- generate (genMemberOf gid)
    let added = chPrefix other
    withKels path $ \kels -> do
        mapM_
            (submitMemberEvent kels >=> refused)
            (chEvents founder <> chEvents other)
        admitAction kels genesis >>= refused
    withConnection path $ \c ->
        execute
            c
            "INSERT INTO removed_history (prefix, events) VALUES (?, 0)"
            (Only added)
    let (add, _) =
            actWith
                [ actionAnchor
                    gid
                    (eventDigest (event genesis))
                    (memberPayload "add" added)
                ]
                admin
    pure
        Ready
            { action = add
            , kept = \kels file -> do
                tip <- fmap Kel.tip <$> lookupMemberKel kels (chPrefix admin)
                headNow <- fmap Group.head <$> lookupChain kels gid
                counts <- withConnection file $ \c ->
                    query
                        c
                        "SELECT events FROM removed_history WHERE prefix = ?"
                        (Only added)
                pure
                    Kept
                        { inSignerHistory = tip == Just (eventDigest (event add))
                        , inGroupChain = headNow == Just (eventDigest (event add))
                        , countStartedOver = null (counts :: [Only Int])
                        }
            }

-- | A refusal fails the test.
refused :: (Show e) => Either e a -> IO ()
refused = either (expectationFailure . show) (const (pure ()))

-- | What a freshly opened store finds in the file.
reopened :: Ready -> FilePath -> IO Kept
reopened r path = withKels path $ \kels -> kept r kels path

{- | Make this statement write a lot and then go on: without end, or
for some seconds. The writing is what shows from outside that the
statement has been reached, because the database file grows.
-}
holdAt :: FilePath -> Text -> Maybe Int -> IO ()
holdAt path statement seconds =
    withConnection path $ \c -> do
        execute_ c "CREATE TABLE held (filler BLOB)"
        execute_ c $
            Query $
                "CREATE TRIGGER hold "
                    <> statement
                    <> " BEGIN INSERT INTO held VALUES (zeroblob(20000000)); \
                       \SELECT count(*) FROM (WITH RECURSIVE c(x) AS \
                       \(SELECT 1 UNION ALL SELECT x + 1 FROM c"
                    <> maybe "" (const " WHERE x < 20000000") seconds
                    <> ") SELECT x FROM c); END"

{- | Wait for what shows that the point is reached. Giving up is only
for a test that is broken; it does not choose the point.
-}
waitFor :: String -> IO Bool -> IO ()
waitFor point reached = go (6000 :: Int)
  where
    go 0 = expectationFailure ("never reached: " <> point)
    go n = do
        yes <- reached
        unless yes $ threadDelay 10000 >> go (n - 1)

grownBeyond :: FilePath -> Integer -> IO Bool
grownBeyond path size = (> size + 5000000) <$> getFileSize path

{- | Run the admission in another process, stop it at the point and
kill it there.
-}
killedAt :: Point -> FilePath -> Ready -> IO ()
killedAt point path r = do
    let marker = path <> ".stopped"
        stop = writeFile marker "" >> forever (threadDelay 1000000)
    mapM_ (\s -> holdAt path s Nothing) (statementAt point)
    size <- getFileSize path
    child <- forkProcess $ flip finally (exitImmediately (ExitFailure 1)) $ do
        armed <- newIORef False
        let clock = do
                now <- readIORef armed
                when (now && point == BeforeDeciding) stop
                pure testTime
        kels <- openMemberKels noApp clock path
        writeIORef armed True
        answer <- admitAction kels (action r)
        when (point == BeforeTheAnswer && isStored answer) stop
        closeMemberKels kels
    let reached = case statementAt point of
            Just _ -> grownBeyond path size
            Nothing -> doesFileExist marker
    waitFor (pointName point) (stillRunning child >> reached)
        `finally` signalProcess sigKILL child
    ended <- getProcessStatus True False child
    ended `shouldBe` Just (Terminated sigKILL False)
    there <- doesFileExist marker
    when there $ removeFile marker
  where
    isStored = either (const False) (const True)
    stillRunning child =
        getProcessStatus False False child >>= notEnded child
    notEnded :: ProcessID -> Maybe ProcessStatus -> IO ()
    notEnded _ Nothing = pure ()
    notEnded _ (Just status) =
        fail ("the program ended before the point: " <> show status)

-- | Whether an outcome is the exception of 'killThread'.
wasKilled :: Either SomeException a -> Bool
wasKilled =
    either ((== Just ThreadKilled) . fromException) (const False)

spec :: Spec
spec = describe "INV-39-ATOMIC/store: an admission that is stopped" $ do
    describe "by killing the program leaves all of it or none" $
        mapM_ killed [minBound .. maxBound]
    describe "by an asynchronous exception, in memory and after reopen" $ do
        it "before anything is decided: none of it" $
            withDb $ \path -> do
                r <- ready path
                armed <- newIORef False
                there <- newEmptyMVar
                never <- newEmptyMVar
                let clock = do
                        now <- readIORef armed
                        when now $ putMVar there () >> takeMVar never
                        pure testTime
                kels <- openMemberKels noApp clock path
                flip finally (closeMemberKels kels) $ do
                    writeIORef armed True
                    done <- newEmptyMVar
                    tid <- forkFinally (admitAction kels (action r)) (putMVar done)
                    takeMVar there
                    killThread tid
                    takeMVar done >>= (`shouldSatisfy` wasKilled)
                    kept r kels path >>= (`shouldBe` nothingKept)
                    reopened r path >>= (`shouldBe` nothingKept)
                    -- the lock was given back
                    writeIORef armed False
                    admitAction kels (action r) >>= (`shouldSatisfy` isRight')
                    kept r kels path >>= (`shouldBe` allKept)

        it
            "inside the transaction: it is held until all of it is stored \
            \and published, and no answer is given"
            $ withDb
            $ \path -> do
                r <- ready path
                holdAt path "AFTER INSERT ON member_kel_events" (Just 3)
                size <- getFileSize path
                kels <- openMemberKels noApp (pure testTime) path
                flip finally (closeMemberKels kels) $ do
                    done <- newEmptyMVar
                    tid <- forkFinally (admitAction kels (action r)) (putMVar done)
                    waitFor "inside the transaction" (grownBeyond path size)
                    -- the statement is still being held
                    early <- tryReadMVar done
                    maybe (pure ()) (const (expectationFailure "missed")) early
                    killThread tid
                    takeMVar done >>= (`shouldSatisfy` wasKilled)
                    kept r kels path >>= (`shouldBe` allKept)
                    reopened r path >>= (`shouldBe` allKept)
  where
    isRight' = either (const False) (const True)
    killed point =
        it (pointName point) $ withDb $ \path -> do
            r <- ready path
            killedAt point path r
            let expected
                    | point == BeforeTheAnswer = allKept
                    | otherwise = nothingKept
            reopened r path >>= (`shouldBe` expected)
            -- the action can be sent again, and then all of it is there
            withConnection path $ \c -> execute_ c "DROP TRIGGER IF EXISTS hold"
            withKels path $ \kels -> do
                admitAction kels (action r) >>= refused
                kept r kels path >>= (`shouldBe` allKept)
