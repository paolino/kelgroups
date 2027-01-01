{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE TupleSections #-}

{- |
Module      : SaidSpec
Description : What a server signs, and to whom it says what
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0
-}
module SaidSpec (spec) where

import Control.Monad (forM_)
import Data.Aeson (Value (..), object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.Key (Key)
import Data.Aeson.KeyMap qualified as KM
import Data.ByteString.Lazy qualified as LBS
import Data.Either (isLeft)
import Data.IORef
    ( atomicModifyIORef'
    , newIORef
    , readIORef
    , writeIORef
    )
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T
import GroupFixtures
    ( actWith
    , actionAnchor
    , appOf
    , closeTestKels
    , genMember
    , genMemberOf
    , genesisConfig
    , genesisOf
    , leavePayload
    , memberPayload
    , openTestKels
    , otherKey
    , testKey
    , testSigner
    , testTime
    , withTestKey
    )
import KelGroups.App (noApp)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store
    ( Opening (GoingOn)
    , deliverAction
    , openMemberKels
    , ownKey
    , sayNow
    , submitMemberEvent
    )
import KelGroups.Said
import KelGroups.ServerKey (serverKey, serverKeyText)
import Keri.Event (eventDigest)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures (Chain (..))
import MemberKelStoreSpec (withDb)
import ServerFixtures
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck

spec :: Spec
spec = describe "what a server says, signed" $ do
    describe "the text" $ do
        prop "is read as it was written" $
            forAll genAnswer $ \a ->
                readAnswer (answerText a) === Just a
        it "is read in no other spelling" $
            mapM_
                (\t -> readAnswer t `shouldBe` Nothing)
                [ "kelgroups last\ng\n01\nd\n5"
                , "kelgroups last\ng\n1\nd\n5\n"
                , "kelgroups last\ng\n1\nd"
                , "kelgroups last\ng\n-1\nd\n5"
                , "kelgroups last\r\ng\n1\nd\n5"
                , "kelgroups read\ng\n1\nd\n5"
                , "kelgroups refused\na\n-\n5"
                , ""
                ]
        it "holds with its key, and with nothing changed" $ do
            let said = say testSigner (Last "g" 3 "d" 7)
            holds said `shouldBe` Just (Last "g" 3 "d" 7)
            holds said{saidText = answerText (Last "g" 3 "e" 7)}
                `shouldBe` Nothing
            holds said{saidKey = otherKey} `shouldBe` Nothing
            holds said{saidSignature = T.reverse (saidSignature said)}
                `shouldBe` Nothing
            serverKey (serverKeyText testKey) `shouldBe` Right testKey
            serverKey (T.drop 1 (serverKeyText testKey))
                `shouldSatisfy` isLeft

    describe "two answers" $ do
        prop "of one history go together, whichever came first" $
            forAll genHistory $ \(says, _) ->
                conjoin
                    [ counterexample (show (a, b)) (not (clash a b))
                    | a <- says
                    , b <- says
                    ]
        prop "of one history go with it, whenever it is shown after" $
            forAll genHistory $ \(says, shown) ->
                conjoin
                    [ counterexample (show a) $
                        not (contradicts "g" (take n shown) a)
                    | a <- says
                    , n <- [count a .. length shown]
                    ]
        prop "of two histories that part are proof at the same place" $
            forAll genHistory $ \(says, _) ->
                conjoin
                    [ property (clash a (Last (ofGroup a) (count a) "another" (at a)))
                    | a <- says
                    ]
        it "say nothing of another group, nor of a refusal" $ do
            let a = Last "g" 3 "x" 7
            clash a (Last "h" 3 "y" 7) `shouldBe` False
            clash a (Refused "x" Nothing "t" 9) `shouldBe` False
            contradicts "h" [] a `shouldBe` False
        it "show fewer actions later on, and an action kept back" $ do
            let a = Last "g" 3 "c" 7
            clash a (Last "g" 2 "b" 8) `shouldBe` True
            clash a (Last "g" 2 "b" 6) `shouldBe` False
            clash a (Last "g" 2 "b" 7) `shouldBe` False
            contradicts "g" ["a", "b"] a `shouldBe` True
            contradicts "g" ["a", "b", "z", "d"] a `shouldBe` True
            contradicts "g" ["a", "b", "c", "d"] a `shouldBe` False

    describe "the key of a server" $ do
        it "is made at the first start and kept" $
            withDb $ \path -> do
                let opened = openMemberKels (GoingOn "test") noApp (pure 0) path
                first' <- opened
                second <- closeTestKels first' >> opened
                ownKey second `shouldBe` ownKey first'
                closeTestKels second
                withDb $ \other -> do
                    third <- openMemberKels (GoingOn "test") noApp (pure 0) other
                    ownKey third `shouldNotBe` ownKey first'
                    closeTestKels third
        it "is the one the tests give it" $
            withDb $ \path -> do
                withTestKey path
                kels <- openMemberKels (GoingOn "test") noApp (pure 0) path
                ownKey kels `shouldBe` testKey
                closeTestKels kels
        it "is told to anybody, and to the page of another server" $
            withServer $ \srv ->
                request srv "GET" "/server" Nothing
                    `shouldReturn` ( 200
                                   , object ["key" .= serverKeyText testKey]
                                   )

    describe "over HTTP" . modifyMaxSuccess (const 10) $ do
        prop "a group is founded only with the key of its server" $
            forAll genMember $ \alice -> ioProperty $
                withServer $ \srv -> do
                    host srv alice
                    let anchor k =
                            object
                                [ "time" .= testTime
                                , "payload"
                                    .= object
                                        [ "t" .= ("genesis" :: Text)
                                        , "config" .= genesisConfig
                                        , "server" .= (k :: Text)
                                        ]
                                ]
                        founding k = post srv (fst (actWith [anchor k] alice))
                    other <- founding (serverKeyText otherKey)
                    broken <- founding "Dnot-a-key"
                    own <- founding (serverKeyText testKey)
                    pure $
                        conjoin
                            [ named other === (409, Just "keyOfAnotherServer")
                            , field "detail" other === Just (String (serverKeyText testKey))
                            , named broken === (400, Just "notAGroupAction")
                            , fst own === 200
                            ]
        prop "every answer about a group is signed, and goes with the others" $
            forAll genTwo $ \(alice0, bob0) -> ioProperty $
                withServer $ \srv -> do
                    mapM_ (host srv) [alice0, bob0]
                    let g = chPrefix alice0
                        (genesis, alice1) = genesisOf alice0
                        (adds, alice2) =
                            acts g genesis (memberPayload "add" (chPrefix bob0)) alice1
                        (first', bob1) = appOf g (digest adds) (String "1") bob0
                        (late, _) = appOf g (digest adds) (String "2") alice2
                    r1 <- post srv genesis
                    r2 <- post srv adds
                    r3 <- post srv first'
                    retried <- post srv adds
                    refused <- post srv late
                    s <- signIn srv alice2
                    reading <- getAs srv s ("/groups/" <> T.unpack g)
                    let lasts = map (fmap known . answered) [r1, r2, r3, retried, reading]
                        line = map digest [genesis, adds, first']
                    pure $
                        conjoin
                            [ lasts
                                === [ Just (1, Just (digest genesis))
                                    , Just (2, Just (digest adds))
                                    , Just (3, Just (digest first'))
                                    , Just (3, Just (digest first'))
                                    , Just (3, Just (digest first'))
                                    ]
                            , named refused === (409, Just "prevNotHead")
                            , answered refused
                                === Just
                                    ( Refused
                                        (digest late)
                                        (Just (digest first'))
                                        (chTip alice2)
                                        testTime
                                    )
                            , conjoin
                                [ property (not (contradicts g line a))
                                | Just a <- map answered [r1, r2, r3, retried, reading]
                                ]
                            , chTip bob1 === digest first'
                            ]
        prop "who is not in a group is told nothing of it" $
            forAll genTwo $ \(alice0, bob0) -> ioProperty $
                withServer $ \srv -> do
                    mapM_ (host srv) [alice0, bob0]
                    let g = chPrefix alice0
                        (genesis, alice1) = genesisOf alice0
                        (adds, alice2) =
                            acts g genesis (memberPayload "add" (chPrefix bob0)) alice1
                        (early, _) = appOf g (digest genesis) (String "x") bob0
                        (leaves, bob1) = acts g adds leavePayload bob0
                        (more, _) = appOf g (digest leaves) (String "y") alice2
                        (nowhere, _) = appOf "Fnowhere" "Fnothing" (String "z") bob1
                    _ <- post srv genesis
                    tooEarly <- post srv early
                    mapM_ (post srv) [adds, leaves, more]
                    -- the same events again, from who has left
                    old <- post srv leaves
                    none <- post srv nowhere
                    pure $
                        conjoin
                            [ named tooEarly === (403, Just "notAMember")
                            , (told =<< answered tooEarly) === Nothing
                            , property (isJust (answered tooEarly))
                            , fst old === 200
                            , answered old === Nothing
                            , named none === (403, Just "notAMember")
                            , (told =<< answered none) === Nothing
                            , property (isJust (answered none))
                            ]
        prop "what its signer has not signed has no answer" $
            forAll genTwo $ \(alice0, bob0) -> ioProperty $
                withServer $ \srv -> do
                    mapM_ (host srv) [alice0, bob0]
                    let (genesis, _) = genesisOf alice0
                        (theirs, _) = genesisOf bob0
                        forged = genesis{signatures = signatures theirs}
                    r <- post srv forged
                    pure $
                        conjoin
                            [ fst r === 422
                            , property . not . isJust $ field "said" r
                            ]

    describe "the time of an answer" $ do
        it "is the one it was decided at" $
            withDb $ \path -> do
                alice <- generate genMember
                clock <- newIORef testTime
                -- each reading is a second later than the one before
                kels <-
                    openTestKels noApp (atomicModifyIORef' clock (\t -> (t + 1, t))) path
                mapM_ (submitMemberEvent kels) (chEvents alice)
                let (genesis, alice1) = genesisOf alice
                    (second, _) = appOf (chPrefix alice) (digest genesis) (String "1") alice1
                forM_ [genesis, second, genesis] $ \action -> do
                    began <- readIORef clock
                    (_, said) <- deliverAction kels action
                    ended <- readIORef clock
                    (at <$> (said >>= holds), ended) `shouldBe` (Just began, began + 1)
                closeTestKels kels
        it "never goes back, whatever the clock does" $
            withDb $ \path -> do
                alice <- generate genMember
                clock <- newIORef testTime
                kels <- openTestKels noApp (readIORef clock) path
                mapM_ (submitMemberEvent kels) (chEvents alice)
                let (genesis, alice1) = genesisOf alice
                    g = chPrefix alice
                    (next, _) = appOf g (digest genesis) (String "1") alice1
                (_, one) <- deliverAction kels genesis
                writeIORef clock (testTime + 60)
                (_, _, two) <- sayNow kels g
                writeIORef clock testTime
                (r, three) <- deliverAction kels next
                r `shouldSatisfy` either (const False) (const True)
                map (fmap at . (>>= holds)) [one, two, three]
                    `shouldBe` map Just [testTime, testTime + 60, testTime + 60]
                [ clash a b
                  | Just a <- map (>>= holds) [one, two]
                  , Just b <- [three >>= holds]
                  ]
                    `shouldBe` [False, False]
                closeTestKels kels
                -- nor from one run to the next
                reopened <- openTestKels noApp (readIORef clock) path
                (_, _, four) <- sayNow reopened g
                (at <$> (four >>= holds)) `shouldBe` Just (testTime + 60)
                closeTestKels reopened

-- | A server that keeps to one history: what it says at some moments, and it.
genHistory :: Gen ([Answer], [Text])
genHistory = do
    n <- chooseInt (1, 8)
    let digests = [T.pack ("d" <> show i) | i <- [1 .. n]]
        go _ _ [] = pure []
        go t k moments = do
            t' <- (t +) <$> choose (0, 2)
            k' <- chooseInt (k, n)
            (Last "g" k' (digests !! (k' - 1)) t' :) <$> go t' k' (drop 1 moments)
    times <- chooseInt (1, 10)
    said <- go 0 1 (replicate times ())
    pure (said, digests)

genAnswer :: Gen Answer
genAnswer =
    oneof
        [ Last <$> word <*> chooseInt (0, 100000) <*> word <*> moment
        , Refused
            <$> word
            <*> oneof [pure Nothing, Just <$> word]
            <*> word
            <*> moment
        ]
  where
    word = T.pack <$> listOf1 (elements ("ABCdef019_" :: String))
    moment = choose (0, 4000000000)

genTwo :: Gen (Chain, Chain)
genTwo = do
    alice <- genMember
    (alice,) <$> genMemberOf (chPrefix alice)

-- | Another action after this one.
acts :: Text -> SignedEvent -> Value -> Chain -> (SignedEvent, Chain)
acts g prior pl = actWith [actionAnchor g (digest prior) pl]

digest :: SignedEvent -> Text
digest = eventDigest . event

host :: Srv -> Chain -> IO ()
host srv c =
    mapM_
        ( \e ->
            request srv "POST" "/kel" (Just (wire e)) >>= (`shouldBe` 200) . fst
        )
        (chEvents c)

post :: Srv -> SignedEvent -> IO (Int, Value)
post srv = request srv "POST" "/actions" . Just . wire

-- | What the answer carries signed, when it holds with the server's key.
answered :: (Int, Value) -> Maybe Answer
answered r = case field "said" r of
    Just (Object o)
        | Just (String k) <- KM.lookup "key" o
        , Just (String t) <- KM.lookup "text" o
        , Just (String s) <- KM.lookup "signature" o
        , Right key <- serverKey k
        , key == testKey ->
            holds (Said key t s)
    _ -> Nothing

known :: Answer -> (Int, Maybe Text)
known = \case
    Last{count, lastAction} -> (count, Just lastAction)
    Refused{groupHead} -> (0, groupHead)

-- | The head a refusal tells.
told :: Answer -> Maybe Text
told = \case
    Refused{groupHead} -> groupHead
    Last{} -> Nothing

field :: Key -> (Int, Value) -> Maybe Value
field k = \case
    (_, Object o) -> KM.lookup k o
    _ -> Nothing

named :: (Int, Value) -> (Int, Maybe Text)
named r =
    ( fst r
    , case field "error" r of Just (String t) -> Just t; _ -> Nothing
    )

wire :: SignedEvent -> LBS.ByteString
wire = encodingToLazyByteString . encodeSignedEvent
