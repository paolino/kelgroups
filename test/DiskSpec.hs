{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : DiskSpec
Description : A store that works from the disk answers as the histories do
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

What is kept beside the histories follows from them: 'closeTestKels' checks
that at the end of every test that closes a store, here and elsewhere.
-}
module DiskSpec (spec) where

import Control.Exception (SomeException, try)
import Control.Monad (foldM, forM, forM_, when)
import Data.Either (isLeft, isRight)
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Database.SQLite.Simple
    ( Only (..)
    , Query (..)
    , execute
    , execute_
    , withConnection
    )
import GroupFixtures (closeTestKels, withTestKey)
import KelGroups.Copy (How (..), copyOf)
import KelGroups.Group hiding (Chain, head)
import KelGroups.Group qualified as Group
import KelGroups.Kel
    ( MemberKel
    , currentKeys
    , kelEvents
    , kelHome
    , kelPrefix
    )
import KelGroups.Kel qualified as Kel
import KelGroups.Kel.Store
import KelGroups.Pieces
import KelGroups.Reading (nothingInClear)
import Keri.Event (Event (..), eventSequenceNumber)
import Keri.Event.Serialize (serializeEvent)
import Keri.Kel (SignedEvent (..))
import LockedGroupSpec hiding (spec)
import MemberKelStoreSpec (followingTables, withDb)
import System.Directory (copyFile)
import Test.Hspec
    ( Spec
    , describe
    , it
    , shouldBe
    , shouldReturn
    , shouldSatisfy
    )
import Test.QuickCheck
    ( choose
    , forAllBlind
    , frequency
    , generate
    , ioProperty
    , vectorOf
    , withMaxSuccess
    )

-- | All that is said of a group from its light state, or from the whole one.
seenOf
    :: Text
    -> Hosted
    -> ( Maybe (Group, Text, Int, GroupIndex)
       , [(Text, Text, Text, Int, ([Text], Int))]
       )
seenOf g Hosted{hostedKels, hostedChains} =
    ( said <$> Map.lookup g hostedChains
    , map one (filter ((== g) . kelHome) (Map.elems hostedKels))
    )
  where
    said c = (chainGroup c, Group.head c, chainCount c, groupIndex hostedKels c)
    one :: MemberKel -> (Text, Text, Text, Int, ([Text], Int))
    one k = (kelPrefix k, kelHome k, Kel.tip k, Kel.lastSn k, currentKeys k)

-- | Give a store what a server has more, in an order it can be taken in.
catchUp :: MemberKels s -> World -> IO ()
catchUp kels w = do
    here <- hostedWhole kels
    let chain = chainOf w
        g = chainId chain
        had x = maybe (-1) Kel.lastSn (Map.lookup x (hostedKels here))
        news =
            Map.mapMaybeWithKey
                ( \x k -> case filter ((> had x) . number) (kelEvents k) of
                    [] -> Nothing
                    es -> Just es
                )
                (hostedKels (server w))
        begins = [e | es <- Map.elems news, e : _ <- [es], number e == 0]
        order =
            drop
                (length (maybe [] chainActions (Map.lookup g (hostedChains here))))
                (chainActions chain)
    forM_ begins $ \e -> submitMemberEvent kels e >>= (`shouldSatisfy` isRight)
    left <- foldM acted (Map.map (filter ((> 0) . number)) news) order
    forM_ (concat (Map.elems left)) $ \e ->
        submitMemberEvent kels e >>= (`shouldSatisfy` isRight)
  where
    -- the changes of key that come before an action are of the same history
    acted left a = do
        let who = signer a
            (first', rest) = break isAction (Map.findWithDefault [] who left)
        forM_ first' $ \e -> submitMemberEvent kels e >>= (`shouldSatisfy` isRight)
        case rest of
            e : more -> do
                admitAction kels e >>= (`shouldSatisfy` isRight)
                pure (Map.insert who more left)
            [] -> error "an action that is in no history"
    isAction e = case event e of
        Interaction{} -> True
        _ -> False

number :: SignedEvent -> Int
number = eventSequenceNumber . event

-- | The events of these ranges, as they are sent.
sent :: MemberKels s -> [Range] -> IO (Map Text [(Int, Text)])
sent kels ranges =
    Map.fromList <$> forM ranges (\r -> (rangeOf r,) <$> gathered r)
  where
    gathered r = do
        box <- newIORef []
        eachOf kels r $ \some -> do
            before <- readIORef box
            writeIORef box (before <> [(n, bytes) | (n, bytes, _) <- some])
        readIORef box

asSent :: Map Text [SignedEvent] -> Map Text [(Int, Text)]
asSent =
    Map.map
        (map (\e -> (number e, TE.decodeUtf8 (serializeEvent (event e)))))

spec :: Spec
spec = describe "a store that works from the disk" $ do
    it "says of a group what its whole history says, reopened or not"
        $ withMaxSuccess 40
        $ forAllBlind
            ( (,,)
                <$> cast
                <*> (choose (1, 14) >>= (`vectorOf` doing))
                <*> vectorOf 15 (frequency [(2, pure False), (1, pure True)])
            )
        $ \(Cast{..}, steps, closes) -> ioProperty $ withServer $ \path -> do
            now <- newIORef (clock world)
            let store = openMemberKels (GoingOn "test") nothingInClear (readIORef now) path
                worlds = scanl (oneMore anna [bruno, carla]) world steps
                next kels (w, closing) = do
                    writeIORef now (clock w)
                    catchUp kels w
                    again <-
                        if closing then closeTestKels kels >> store else pure kels
                    compared again w
                    pure again
            first' <- store
            foldM next first' (zip worlds closes) >>= closeTestKels

    it
        "goes on without reading the histories again, unless asked or by another program"
        $ withServer
        $ \path -> do
            Cast{..} <- generate cast
            let w = foldl (\x n -> says anna (T.pack (show n)) x) world [1 :: Int .. 6]
                store how = openMemberKels how nothingInClear (pure (clock w)) path
                fails how =
                    (try (store how >>= closeMemberKels) :: IO (Either SomeException ()))
                        >>= (`shouldSatisfy` isLeft)
            kels <- store (GoingOn "test")
            catchUp kels w
            closeTestKels kels
            withConnection path $ \c ->
                execute
                    c
                    "UPDATE member_kel_events SET signatures = '[]' \
                    \WHERE prefix = ? AND sn = 2"
                    (Only anna)
            again <- store (GoingOn "test")
            seenOf anna <$> groupNow again anna
                `shouldReturn` seenOf anna (server w)
            closeMemberKels again
            fails (Checking "test")
            fails (GoingOn "a later program")
            -- what was kept is as it was
            store (GoingOn "test") >>= closeMemberKels

    it "takes over the file of a program that kept the histories only" $
        withServer $ \path -> do
            (steps, w, anna) <- afterSome 12
            let store =
                    openMemberKels (GoingOn "test") nothingInClear (pure (clock w)) path
            kels <- store
            mapM_ (catchUp kels) steps
            closeTestKels kels
            withConnection path $ \c ->
                forM_ followingTables $ \t ->
                    execute_ c (Query ("DROP TABLE " <> t))
            again <- store
            seenOf anna <$> groupNow again anna
                `shouldReturn` seenOf anna (server w)
            closeTestKels again

    it "notices what such a program has written since" $
        withServer $ \path -> withDb $ \later -> do
            (steps, w, anna) <- afterSome 5
            let after = says anna "more" w
                store = openMemberKels (GoingOn "test") nothingInClear (pure (clock after))
            kels <- store path
            mapM_ (catchUp kels) steps
            closeTestKels kels
            copyFile path later
            went <- store later
            catchUp went after
            closeTestKels went
            withConnection path $ \c -> do
                execute c "ATTACH ? AS later" (Only later)
                execute_
                    c
                    "INSERT INTO member_kel_events SELECT * FROM later.member_kel_events \
                    \AS l WHERE NOT EXISTS (SELECT 1 FROM main.member_kel_events AS m \
                    \WHERE m.prefix = l.prefix AND m.sn = l.sn)"
            again <- store path
            seenOf anna <$> groupNow again anna
                `shouldReturn` seenOf anna (server after)
            closeTestKels again

    it "serves more groups than stay in memory" $
        withServer $ \path -> do
            casts <- generate (vectorOf (inMemory + 6) cast)
            now <- newIORef 0
            kels <-
                openMemberKels (GoingOn "test") nothingInClear (readIORef now) path
            let here Cast{anna, world} = do
                    writeIORef now (clock world)
                    started <-
                        startFrom kels Nothing Recover $
                            fromJust (copyOf (server world) anna)
                    started `shouldSatisfy` isRight
                    pure (anna, world)
                more (anna, w) = do
                    let w' = says anna "here" w
                    writeIORef now (clock w')
                    catchUp kels w'
                    pure (anna, w')
            ends <- mapM here casts >>= mapM more >>= mapM more
            forM_ ends $ \(anna, w) -> do
                Hosted{hostedChains} <- groupNow kels anna
                (Group.head <$> Map.lookup anna hostedChains)
                    `shouldBe` Just (Group.head (chainOf w))
            closeTestKels kels
  where
    -- with the key that the actions of these tests name
    withServer k = withDb $ \path -> withTestKey path >> k path
    compared kels w = do
        let chain = chainOf w
            g = chainId chain
            whole = server w
            everybody = Map.keys (hostedKels whole)
        now <- groupNow kels g
        seenOf g now `shouldBe` seenOf g whole
        forM_ everybody $ \x -> do
            own <- personNow kels x
            seenOf g own `shouldBe` seenOf g whole
            keysNow kels now g x `shouldReturn` keysTold x chain
        -- whatever of the histories somebody has, and however much they ask
        most <- generate (choose (1, 6))
        have <-
            generate . fmap (Map.fromList . zip everybody) $
                forM
                    everybody
                    ( \x ->
                        toInteger
                            <$> choose (-1, maybe 0 Kel.lastSn (Map.lookup x (hostedKels whole)))
                    )
        -- one who has all but the last of their own, and nothing of the others
        let almost =
                [ Map.singleton x (toInteger (Kel.lastSn k) - 1)
                | (x, k) <- Map.toList (hostedKels whole)
                ]
        forM_ (have : Map.empty : almost) $ \h -> do
            let wanted = pieceOf (hostedKels whole) chain h most
            given <- pieceNow kels now g h most
            fmap fst given `shouldBe` fmap pieceEnd wanted
            forM_ ((,) <$> given <*> wanted) $ \((_, ranges), piece) ->
                sent kels ranges `shouldReturn` asSent (pieceEvents piece)
        when (chainCount chain > 0) $
            lookupChain kels g `shouldReturn` Just chain
    -- one step after the other: a key is made for the keys the others have then
    afterSome n = do
        Cast{..} <- generate cast
        steps <- generate (vectorOf n doing)
        let worlds = scanl (oneMore anna [bruno, carla]) world steps
        pure (worlds, last worlds, anna)
