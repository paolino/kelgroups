{- |
Module      : WaitingSpec
Description : What a server keeps of identities that are in no group
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Strangers fill the room there is for them, and only that.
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
import GroupFixtures (actWith, groupOf)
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
import Test.Hspec (Spec, describe, it, shouldBe, shouldReturn)
import Test.QuickCheck (generate)

data Bench = Bench
    { bKels :: MemberKels ()
    , bClock :: IORef Integer
    , bPath :: FilePath
    , bGroup :: Text
    , bHead :: Text
    , bAlice :: Chain
    }

-- | Room for three events for a group and two elsewhere, for ten seconds.
small :: Waiting
small = Waiting 3 2 10

-- | Alice's group on a server with little room, at time 1000.
withGroup :: (Bench -> IO a) -> IO a
withGroup act = withDb $ \path -> do
    clock <- newIORef 1000
    kels <- openMemberKelsWith small noApp (readIORef clock) path
    alice <- generate (startChain <$> genKeySet <*> genKeySet)
    host kels alice `shouldReturn` Nothing
    let (g, alice') = says Nothing (Genesis (Config 1000 600 (MoreThan 1 2) 1)) alice
    Right founded <- admitAction kels g
    r <-
        act (Bench kels clock path (groupOf g) (admittedHead founded) alice')
    closeMemberKels kels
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
    it "are taken up to a number for each group, and stored no further" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 4
            forM_ (take 3 js) $ \j -> host (bKels b) j `shouldReturn` Nothing
            before <- withConnection (bPath b) dumpTables
            host (bKels b) (js !! 3) `shouldReturn` Just TooManyWaiting
            withConnection (bPath b) dumpTables `shouldReturn` before

    it "cannot use the room of a group for another, nor grow by rotations" $
        withGroup $ \b -> do
            fs <- founders 2
            nowhere <- joiners (chPrefix (fs !! 1)) 1
            forM_ (nowhere <> take 1 fs) $ \j ->
                host (bKels b) j `shouldReturn` Nothing
            host (bKels b) (fs !! 1) `shouldReturn` Just TooManyWaiting
            keys <- generate genKeySet
            submit (bKels b) (fst (rotateChain keys (fs !! 0)))
                `shouldReturn` Just TooManyWaiting
            js <- joiners (bGroup b) 1
            forM_ js $ \j -> host (bKels b) j `shouldReturn` Nothing

    it "never take the room of members, who go on replacing their keys" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 4
            forM_ (take 3 js) $ \j -> host (bKels b) j `shouldReturn` Nothing
            -- Added, one of them no longer waits, and leaves room
            let (add, alice) =
                    says
                        (Just (bGroup b, bHead b))
                        (Add (chPrefix (js !! 0)))
                        (bAlice b)
            Right _ <- admitAction (bKels b) add
            host (bKels b) (js !! 3) `shouldReturn` Nothing
            forM_ [alice, js !! 0] $ \c -> do
                keys <- generate genKeySet
                submit (bKels b) (fst (rotateChain keys c))
                    `shouldReturn` Nothing

    it "are forgotten after some time" $
        withGroup $ \b -> do
            js <- joiners (bGroup b) 5
            forM_ (take 2 js) $ \j -> host (bKels b) j `shouldReturn` Nothing
            let (add, _) =
                    says
                        (Just (bGroup b, bHead b))
                        (Add (chPrefix (js !! 0)))
                        (bAlice b)
            Right _ <- admitAction (bKels b) add
            modifyIORef' (bClock b) (+ 8)
            forM_ (take 2 (drop 2 js)) $ \j ->
                host (bKels b) j `shouldReturn` Nothing
            modifyIORef' (bClock b) (+ 2)
            host (bKels b) (js !! 4) `shouldReturn` Just TooManyWaiting
            modifyIORef' (bClock b) (+ 1)
            host (bKels b) (js !! 4) `shouldReturn` Nothing
            -- Not who was added as long ago, nor who came later
            mapM (here b) js `shouldReturn` [True, False, True, True, True]
            withConnection (bPath b) $ \c -> do
                rows <-
                    query
                        c
                        "SELECT count(*) FROM member_kel_events WHERE prefix = ?"
                        (Only (chPrefix (js !! 1)))
                rows `shouldBe` [Only (0 :: Int)]
            -- The same after a restart, and there is room again for them
            again <-
                openMemberKelsWith small noApp (readIORef (bClock b)) (bPath b)
            mapM (fmap isJust . lookupMemberKel again . chPrefix) js
                `shouldReturn` [True, False, True, True, True]
            modifyIORef' (bClock b) (+ 100)
            host again (js !! 1) `shouldReturn` Nothing
            closeMemberKels again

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
                openMemberKelsWith small noApp (readIORef (bClock b)) (bPath b)
            modifyIORef' (bClock b) (+ 10)
            host again (js !! 1) `shouldReturn` Nothing
            modifyIORef' (bClock b) (+ 1)
            host again (js !! 2) `shouldReturn` Nothing
            mapM (fmap isJust . lookupMemberKel again . chPrefix) js
                `shouldReturn` [False, True, True]
            -- The founder, whom no row names either, stays
            isJust <$> lookupMemberKel again (bGroup b) `shouldReturn` True
            closeMemberKels again

    it "come with no copy, and can come back after one" $
        withGroup $ \b -> do
            j <- head' <$> joiners (bGroup b) 1
            whole <- fromJust . (`copyOf` bGroup b) <$> hostedNow (bKels b)
            withDb $ \path -> do
                there <-
                    openMemberKelsWith small noApp (readIORef (bClock b)) path
                host there j `shouldReturn` Nothing
                let start = fmap void . startFrom there Nothing Recover
                start whole{copyKels = chEvents j : copyKels whole}
                    `shouldReturn` Left (CopyRefused (NotOfThisGroup (chPrefix j)))
                start whole `shouldReturn` Right ()
                isJust <$> lookupMemberKel there (chPrefix j)
                    `shouldReturn` False
                host there j `shouldReturn` Nothing
                closeMemberKels there

    it "count in the room of their group from when it is founded" $
        withDb $ \path -> do
            clock <- newIORef 1000
            kels <-
                openMemberKelsWith (Waiting 2 9 10) noApp (readIORef clock) path
            alice <- head' <$> founders 1
            js <- joiners (chPrefix alice) 4
            forM_ (alice : take 3 js) $ \c -> host kels c `shouldReturn` Nothing
            let (g, _) =
                    says Nothing (Genesis (Config 1000 600 (MoreThan 1 2) 1)) alice
            isRight <$> admitAction kels g `shouldReturn` True
            -- One too many came before the group: they stay, no more is taken
            host kels (js !! 3) `shouldReturn` Just TooManyWaiting
            modifyIORef' clock (+ 11)
            host kels (js !! 3) `shouldReturn` Nothing
            mapM (fmap isJust . lookupMemberKel kels . chPrefix) js
                `shouldReturn` [False, False, False, True]
            closeMemberKels kels
  where
    head' = (!! 0)
