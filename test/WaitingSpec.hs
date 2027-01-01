{- |
Module      : WaitingSpec
Description : What a server keeps of identities that are in no group
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Strangers fill the room there is for them, and only that; who was
removed adds only so much more to their own history.
-}
module WaitingSpec (spec) where

import Control.Monad (forM_, replicateM, void)
import Data.Either (isRight)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Data.Maybe (fromJust, isJust)
import Data.Text (Text)
import Database.SQLite.Simple
    ( Only (..)
    , execute_
    , query
    , withConnection
    )
import GroupFixtures
    ( actWith
    , closeTestKels
    , groupOf
    , testKey
    , testSigner
    )
import KelGroups.App (noApp)
import KelGroups.Copy (Copy (..), How (..), StartRefusal (..), copyOf)
import KelGroups.Group
    ( Admission (..)
    , Config (..)
    , Payload (..)
    , ThresholdRule (..)
    , actionAnchor
    , noLocking
    )
import KelGroups.Kel (KelRefusal (..))
import KelGroups.Kel.Store
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures
    ( Chain (..)
    , genKeySet
    , rotateChain
    , startChain
    , startIn
    )
import MemberKelStoreSpec (dumpTables, withDb)
import Test.Hspec (Spec, describe, it, shouldReturn)
import Test.QuickCheck (generate)

data Bench = Bench
    { bKels :: MemberKels ()
    , bClock :: IORef Integer
    , bPath :: FilePath
    , bGroup :: Text
    , bHead :: Text
    , bAlice :: Chain
    }

{- | Room for three events for a group and two elsewhere, for ten
seconds, and two events more of who was removed.
-}
small :: Waiting
small = Waiting 3 2 10 2

-- | Alice's group on a server with little room, at time 1000.
withGroup :: (Bench -> IO a) -> IO a
withGroup act = withDb $ \path -> do
    clock <- newIORef 1000
    kels <-
        openMemberKelsWith
            (pure testSigner)
            small
            (GoingOn "test")
            noApp
            (readIORef clock)
            path
    alice <- generate (startChain <$> genKeySet <*> genKeySet)
    host kels alice `shouldReturn` Nothing
    let (g, alice') =
            says
                Nothing
                (Genesis (Config 1000 600 (MoreThan 1 2) 1) testKey)
                alice
    Right founded <- admitAction kels g
    r <-
        act (Bench kels clock path (groupOf g) (admittedHead founded) alice')
    closeTestKels kels
    pure r

says :: Maybe (Text, Text) -> Payload -> Chain -> (SignedEvent, Chain)
says at pl = actWith [actionAnchor 1000 at pl noLocking]

submit :: MemberKels s -> SignedEvent -> IO (Maybe KelRefusal)
submit kels se = either Just (const Nothing) <$> submitMemberEvent kels se

-- | Everything of an identity, up to the first refusal.
host :: MemberKels s -> Chain -> IO (Maybe KelRefusal)
host kels = go . chEvents
  where
    go = \case
        [] -> pure Nothing
        se : more -> submit kels se >>= maybe (go more) (pure . Just)

joiners :: Text -> Int -> IO [Chain]
joiners g n = replicateM n $ generate (startIn g <$> genKeySet <*> genKeySet)

founders :: Int -> IO [Chain]
founders n = replicateM n $ generate (startChain <$> genKeySet <*> genKeySet)

here :: Bench -> Chain -> IO Bool
here b c = isJust <$> lookupMemberKel (bKels b) (chPrefix c)

spec :: Spec
spec = describe "identities that are in no group" $ do
    it
        "are kept up to a number for each group, the longest waiting giving way"
        $ withGroup
        $ \b -> do
            js <- joiners (bGroup b) 4
            forM_ (take 3 js) $ \j -> host (bKels b) j `shouldReturn` Nothing
            host (bKels b) (js !! 3) `shouldReturn` Nothing
            mapM (here b) js `shouldReturn` [False, True, True, True]
            rowsOf b (js !! 0) `shouldReturn` 0
            -- Who gave way comes again, and the next one gives way
            host (bKels b) (js !! 0) `shouldReturn` Nothing
            mapM (here b) js `shouldReturn` [True, False, True, True]

    it "cannot use the room of a group for another, nor grow by rotations" $
        withGroup $ \b -> do
            fs <- founders 2
            nowhere <- joiners (chPrefix (fs !! 1)) 1
            js <- joiners (bGroup b) 3
            forM_ (js <> nowhere <> take 1 fs) $ \j ->
                host (bKels b) j `shouldReturn` Nothing
            host (bKels b) (fs !! 1) `shouldReturn` Nothing
            mapM (here b) (nowhere <> fs) `shouldReturn` [False, True, True]
            mapM (here b) js `shouldReturn` [True, True, True]
            -- A rotation takes nobody's place
            keys <- generate genKeySet
            before <- withConnection (bPath b) dumpTables
            submit (bKels b) (fst (rotateChain keys (fs !! 0)))
                `shouldReturn` Just TooManyWaiting
            withConnection (bPath b) dumpTables `shouldReturn` before

    it "never take the room of members, who go on replacing their keys" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 5
            forM_ (take 3 js) $ \j -> host (bKels b) j `shouldReturn` Nothing
            -- Added, the longest waiting no longer waits, and leaves room
            let (add, alice) =
                    says
                        (Just (bGroup b, bHead b))
                        (Add (chPrefix (js !! 0)))
                        (bAlice b)
            Right _ <- admitAction (bKels b) add
            host (bKels b) (js !! 3) `shouldReturn` Nothing
            mapM (here b) (take 4 js) `shouldReturn` [True, True, True, True]
            host (bKels b) (js !! 4) `shouldReturn` Nothing
            mapM (here b) js `shouldReturn` [True, False, True, True, True]
            forM_ [alice, js !! 0] $ \c -> do
                keys <- generate genKeySet
                submit (bKels b) (fst (rotateChain keys c))
                    `shouldReturn` Nothing

    it "of who was removed add only so much more, until added again" $
        withGroup $ \b -> do
            j <- head' <$> joiners (bGroup b) 1
            host (bKels b) j `shouldReturn` Nothing
            let at d = Just (bGroup b, d)
                (add, alice) = says (at (bHead b)) (Add (chPrefix j)) (bAlice b)
            Right added <- admitAction (bKels b) add
            -- What a member adds is not counted
            member <- rotations b 3 j
            let (leave, gone) = says (at (admittedHead added)) Leave member
            Right left <- admitAction (bKels b) leave
            former <- rotations b 2 gone
            keys <- generate genKeySet
            let third = fst (rotateChain keys former)
            before <- withConnection (bPath b) dumpTables
            submit (bKels b) third `shouldReturn` Just TooManyAfterRemoval
            withConnection (bPath b) dumpTables `shouldReturn` before
            -- The same after a restart
            again <-
                openMemberKelsWith
                    (pure testSigner)
                    small
                    (GoingOn "test")
                    noApp
                    (readIORef (bClock b))
                    (bPath b)
            submit again third `shouldReturn` Just TooManyAfterRemoval
            closeTestKels again
            -- Members go on as before
            alice' <- rotations b 4 alice
            -- Added again, the count starts over at the next removal
            let (readd, _) =
                    says (at (admittedHead left)) (Add (chPrefix j)) alice'
            Right readded <- admitAction (bKels b) readd
            back <- rotations b 3 former
            let (leaveAgain, goneAgain) =
                    says (at (admittedHead readded)) Leave back
            Right _ <- admitAction (bKels b) leaveAgain
            last' <- rotations b 2 goneAgain
            keys' <- generate genKeySet
            submit (bKels b) (fst (rotateChain keys' last'))
                `shouldReturn` Just TooManyAfterRemoval

    it "are forgotten after some time" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 4
            forM_ (take 2 js) $ \j -> host (bKels b) j `shouldReturn` Nothing
            let (add, _) =
                    says
                        (Just (bGroup b, bHead b))
                        (Add (chPrefix (js !! 0)))
                        (bAlice b)
            Right _ <- admitAction (bKels b) add
            modifyIORef' (bClock b) (+ 10)
            host (bKels b) (js !! 2) `shouldReturn` Nothing
            here b (js !! 1) `shouldReturn` True
            modifyIORef' (bClock b) (+ 1)
            host (bKels b) (js !! 3) `shouldReturn` Nothing
            -- Not who was added as long ago, nor who came later
            mapM (here b) js `shouldReturn` [True, False, True, True]
            rowsOf b (js !! 1) `shouldReturn` 0
            -- The same after a restart
            again <-
                openMemberKelsWith
                    (pure testSigner)
                    small
                    (GoingOn "test")
                    noApp
                    (readIORef (bClock b))
                    (bPath b)
            mapM (fmap isJust . lookupMemberKel again . chPrefix) js
                `shouldReturn` [True, False, True, True]
            modifyIORef' (bClock b) (+ 100)
            host again (js !! 1) `shouldReturn` Nothing
            closeTestKels again

    it "are forgotten also while there is room" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 2
            host (bKels b) (js !! 0) `shouldReturn` Nothing
            modifyIORef' (bClock b) (+ 11)
            host (bKels b) (js !! 1) `shouldReturn` Nothing
            mapM (here b) js `shouldReturn` [False, True]

    it "of an earlier version wait from the day this one starts" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 3
            host (bKels b) (js !! 0) `shouldReturn` Nothing
            withConnection (bPath b) $ \c ->
                execute_ c "DELETE FROM waiting_since"
            modifyIORef' (bClock b) (+ 100)
            again <-
                openMemberKelsWith
                    (pure testSigner)
                    small
                    (GoingOn "test")
                    noApp
                    (readIORef (bClock b))
                    (bPath b)
            modifyIORef' (bClock b) (+ 10)
            host again (js !! 1) `shouldReturn` Nothing
            modifyIORef' (bClock b) (+ 1)
            host again (js !! 2) `shouldReturn` Nothing
            mapM (fmap isJust . lookupMemberKel again . chPrefix) js
                `shouldReturn` [False, True, True]
            -- The founder, whom no row names either, stays
            isJust <$> lookupMemberKel again (bGroup b) `shouldReturn` True
            closeTestKels again

    it "come with no copy, and can come back after one" $
        withGroup $ \b -> do
            j <- head' <$> joiners (bGroup b) 1
            whole <- fromJust . (`copyOf` bGroup b) <$> hostedWhole (bKels b)
            withDb $ \path -> do
                there <-
                    openMemberKelsWith
                        (pure testSigner)
                        small
                        (GoingOn "test")
                        noApp
                        (readIORef (bClock b))
                        path
                host there j `shouldReturn` Nothing
                let start = fmap void . startFrom there Nothing Recover
                start whole{copyKels = chEvents j : copyKels whole}
                    `shouldReturn` Left (CopyRefused (NotOfThisGroup (chPrefix j)))
                start whole `shouldReturn` Right ()
                isJust <$> lookupMemberKel there (chPrefix j)
                    `shouldReturn` False
                host there j `shouldReturn` Nothing
                closeTestKels there

    it "count in the room of their group from when it is founded" $
        withDb $ \path -> do
            clock <- newIORef 1000
            kels <-
                openMemberKelsWith
                    (pure testSigner)
                    (Waiting 2 9 10 2)
                    (GoingOn "test")
                    noApp
                    (readIORef clock)
                    path
            alice <- head' <$> founders 1
            js <- joiners (chPrefix alice) 4
            forM_ (alice : take 3 js) $ \c -> host kels c `shouldReturn` Nothing
            let (g, _) =
                    says
                        Nothing
                        (Genesis (Config 1000 600 (MoreThan 1 2) 1) testKey)
                        alice
            isRight <$> admitAction kels g `shouldReturn` True
            -- One too many came before the group: they stay until the next
            -- one comes, who takes the place of the two longest waiting
            host kels (js !! 3) `shouldReturn` Nothing
            mapM (fmap isJust . lookupMemberKel kels . chPrefix) js
                `shouldReturn` [False, False, True, True]
            closeTestKels kels
  where
    head' = (!! 0)
    rowsOf b c = withConnection (bPath b) $ \conn -> do
        rows <-
            query
                conn
                "SELECT count(*) FROM member_kel_events WHERE prefix = ?"
                (Only (chPrefix c))
        pure (sum (map fromOnly rows) :: Int)
    rotations b n c
        | n == (0 :: Int) = pure c
        | otherwise = do
            keys <- generate genKeySet
            let (se, c') = rotateChain keys c
            submit (bKels b) se `shouldReturn` Nothing
            rotations b (n - 1) c'
