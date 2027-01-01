{-# LANGUAGE RecordWildCards #-}

{- |
Module      : CheckpointSpec
Description : A group that goes on without the history before
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The Lean theorems of @KelGroups.Sovereign.Checkpoint@ and its companions as
properties of the program, over the same people as "LockedGroupSpec": one group
goes on twice, on a server that has everything and on one that was given a
checkpoint, and nobody can tell the two apart.
-}
module CheckpointSpec (spec) where

import Control.Monad (forM_)
import Data.Aeson (Value (..), decode, encode, object, toJSON, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Bifunctor (first)
import Data.ByteString.Lazy qualified as LB
import Data.Either (fromRight, isLeft, isRight)
import Data.Foldable (toList)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust, fromMaybe, isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Database.SQLite.Simple (Only (..), execute, withConnection)
import GroupFixtures (closeTestKels, testKey)
import KelGroups.Address (address)
import KelGroups.Checkpoint
import KelGroups.Copy
import KelGroups.Group hiding (Chain, head)
import KelGroups.Group qualified as Group
import KelGroups.Kel
    ( Standing (..)
    , kelEvents
    , rotate
    , tip
    )
import KelGroups.Kel.Codec (decodeSignedEvent, encodeSignedEvent)
import KelGroups.Kel.Store
    ( Opening (..)
    , admitAction
    , heldOut
    , holdOut
    , hostedWhole
    , openMemberKels
    , startFrom
    )
import KelGroups.Reading
import KelGroups.Replay (From (..), ReplayError (..), lineOf)
import Keri.Event
    ( Event (Rotation)
    , eventPrefix
    , eventSequenceNumber
    )
import Keri.Kel (SignedEvent (..))
import LockedGroupSpec hiding (spec)
import MemberKelFixtures (genKeySetSized)
import ServerFixtures (bearer, getAs, requestWith, serving, signIn)
import System.Directory (removeFile)
import System.IO.Temp (emptySystemTempFile)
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
    , conjoin
    , counterexample
    , forAllBlind
    , generate
    , vectorOf
    , (===)
    )

-- | The checkpoint this member's program makes of the last action.
cutBy :: Text -> World -> Either Uncut Checkpoint
cutBy who w =
    checkpointOf
        wordsSaid
        (hostedKels (server w))
        (chainOf w)
        (ok (reads' who w))

vouches :: Text -> Checkpoint -> World -> World
vouches who c = does who (Vouch (pointHead c) (checkpointPrint c))

{- | Somebody who has nothing but the checkpoint, and asks the server for what
came after it.
-}
begins
    :: (Checkpoint -> From)
    -> Checkpoint
    -> World
    -> Either ReplayError World
begins from c w = do
    let news = since (fromEvents c) w
        kels = ok (standings c >>= (`withNews` news))
        g = chainId (chainOf w)
    chain <- lineOf (from c) kels g (Group.head (chainOf w))
    pure
        w
            { server =
                nowhere{hostedKels = kels, hostedChains = Map.singleton g chain}
            }

-- | By the signatures of the admins.
given :: Checkpoint -> World -> Either ReplayError World
given = begins Given

-- | From what one has worked out oneself.
resumed :: Checkpoint -> World -> World
resumed c = ok . begins Own c

fromEvents :: Checkpoint -> Map.Map Text Int
fromEvents c =
    Map.fromList [(standingPrefix s, standingSn s) | s <- pointPeople c]

-- | What the server has of each history after these events, or all of it.
since :: Map.Map Text Int -> World -> Map.Map Text [SignedEvent]
since have w =
    Map.filter (not . null) $
        Map.mapWithKey (\x -> after x . kelEvents) (hostedKels (server w))
  where
    after x = case Map.lookup x have of
        Nothing -> id
        Just sn -> filter ((> sn) . eventSequenceNumber . event)

-- | What was signed between these two, on a third.
sentToo :: World -> World -> World -> World
sentToo from to third = to{server = foldl takes (server third) news}
  where
    news =
        concat . Map.elems $
            Map.intersectionWith
                (\old new -> drop (length (kelEvents old)) (kelEvents new))
                (hostedKels (server from))
                (hostedKels (server to))
    takes h se = case event se of
        Rotation{} ->
            h
                { hostedKels =
                    Map.adjust
                        (ok . (`rotate` se))
                        (eventPrefix (event se))
                        (hostedKels h)
                }
        _ -> admittedState (ok (admit testKey (clock to) h se))

nowhere :: Hosted
nowhere = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty

size :: [Value] -> Map.Map Text [SignedEvent] -> Int
size more events =
    sum . map fromIntegral $
        map (LB.length . encode) more
            <> [ LB.length (encodingToLazyByteString (encodeSignedEvent e))
               | es <- Map.elems events
               , e <- es
               ]

spec :: Spec
spec = describe "a group that goes on from a checkpoint" $ do
    it "is the same group, after any run and through any other"
        $ forAllBlind
            ( (,,)
                <$> cast
                <*> (choose (0, 10) >>= (`vectorOf` doing))
                <*> (choose (0, 10) >>= (`vectorOf` doing))
            )
        $ \(Cast{..}, before, after) ->
            let next = oneMore anna [bruno, carla]
                w = says anna "here" (foldl next world before)
                c = ok (cutBy anna w)
                signed = vouches anna c w
                -- one runs, and what is signed there is sent to the other
                both (l, s) does1 = let l' = does1 l in (l', sentToo l l' s)
                (long, same) =
                    foldl
                        both
                        (signed, resumed c signed)
                        (map (flip next) after <> [says anna "last"])
                ms = groupMembers' long
                would m = writes m Present (Just "more")
            in  conjoin
                    [ counterexample "who has the history can tell it" $
                        cutAt (hostedKels (server long)) (chainOf long) (pointCount c)
                            === Just c{pointInside = ""}
                    , counterexample "who makes it" $
                        map (`cutBy` w) (groupMembers' w)
                            === map (const (Right c)) (groupMembers' w)
                    , counterexample "the group" $
                        (chainGroup (chainOf same), Group.head (chainOf same))
                            === (chainGroup (chainOf long), Group.head (chainOf long))
                    , counterexample "how many actions" $
                        chainCount (chainOf same) === chainCount (chainOf long)
                    , counterexample "the histories" $
                        Map.map tip (hostedKels (server same))
                            === Map.map tip (hostedKels (server long))
                    , counterexample "what members read" $
                        map (`hears` same) ms === map (`hears` long) ms
                    , counterexample "what members would write" $
                        map (`would` same) ms === map (`would` long) ms
                    , counterexample "the next checkpoint" $
                        cutBy anna same === cutBy anna long
                    ]

    it "is read by who comes later and by who has replaced their key" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            -- Bruno's change of key is after his last action
            short = resumed c (vouches anna c (replacesKey bruno next w))
            later = says carla "three" . says bruno "two" . does anna (Add carla)
        hears bruno short `shouldBe` Right ["one"]
        let end = later short
        map (`hears` end) [anna, bruno, carla]
            `shouldBe` replicate 3 (Right ["one", "two", "three"])

    it "is taken only when more admins have signed than have not" $ do
        Cast{..} <- generate cast
        let w =
                says bruno "one"
                    . promotes anna anna bruno
                    . does anna (Add bruno)
                    $ world
            c = ok (cutBy anna w)
            one = vouches anna c w
            both = vouches bruno c one
        refusal (given c w) `shouldBe` Just (ReplayNotVouched [bruno, anna])
        refusal (given c one) `shouldBe` Just (ReplayNotVouched [bruno])
        refusal (given c (vouches anna c one))
            `shouldBe` Just (ReplayNotVouched [bruno])
        refusal (given c both) `shouldBe` Nothing
        -- and enough once is enough
        refusal (given c (does anna (Add carla) both)) `shouldBe` Nothing

    it "is signed for by admins alone, and that changes nothing else" $ do
        Cast{..} <- generate cast
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            word = Vouch (pointHead c) (checkpointPrint c)
            by who = signs who word (ok (writes who word Nothing w)) w
            signed = ok (by anna)
        either Just (const Nothing) (by bruno) `shouldBe` Just NotAnAdmin
        chainGroup (chainOf signed) `shouldBe` chainGroup (chainOf w)
        hears bruno signed `shouldBe` hears bruno w

    it "is not another one than was signed for" $ do
        Cast{..} <- generate cast
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            signed = vouches anna c w
            state = pointState c
            others =
                [ c{pointState = state{groupRoster = Roster [bruno, anna] [bruno]}}
                , c{pointState = state{lastTime = 0}}
                , c{pointCount = 1}
                , c
                    { pointPeople =
                        filter ((/= anna) . standingPrefix) (pointPeople c)
                    }
                , c{pointInside = pointInside (ok (cutBy anna (says anna "x" w)))}
                ]
        map (isLeft . (`given` signed)) others
            `shouldBe` map (const True) others
        -- of what is locked in it nothing is read with another key
        T.length (pointInside c) `shouldSatisfy` (> 24)

    it "keeps who has left, so that nobody takes their name" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        let w =
                says anna "one"
                    . removes anna carla
                    . replacesKey carla next
                    . does anna (Add carla)
                    $ world
            c = ok (cutBy anna w)
            short = ok (given c (vouches anna c w))
        map standingPrefix (pointPeople c) `shouldSatisfy` elem carla
        Map.member carla (hostedKels (server short)) `shouldBe` True

    it "is made only where the key is right" $ do
        Cast{..} <- generate cast
        let w = says bruno "one" . does anna (Add bruno) $ world
            left = removes anna bruno w
        cutBy anna left `shouldBe` Left KeyToMake
        either show (const "made") (cutBy anna (does anna Present left))
            `shouldBe` "made"

    it "is not made on a key that somebody was given wrong" $ do
        cast'@Cast{..} <- generate cast
        let Changed{good, bad} = changed cast'
        cutBy bruno good `shouldSatisfy` isRight
        -- Bruno's own copy is right, Anna's is not
        cutBy bruno bad `shouldBe` Left KeyToMake
        cutBy anna bad `shouldBe` Left KeyToMake

    it
        "is taken by a member for what the admins signed, not for the server's word"
        $ do
            Cast{..} <- generate cast
            let w =
                    says bruno "one"
                        . promotes anna anna bruno
                        . does anna (Add bruno)
                        $ world
                c = ok (cutBy anna w)
                one = vouches anna c w
                both = says anna "two" (vouches bruno c one)
                line there from =
                    lineOf
                        from
                        (hostedKels (server there))
                        anna
                        (Group.head (chainOf there))
                early = resumed c both
                atOnce =
                    lineOf (Given c) (ok (standings c)) anna (pointHead c)
            line early (Given c) `shouldBe` Right (chainOf early)
            -- as the server would give it before anybody has signed
            atOnce `shouldBe` Left (ReplayNotVouched [bruno, anna])
            -- the histories and the checkpoint go together
            line early Founding `shouldSatisfy` notFromThere
            line both (Given c) `shouldSatisfy` notFromThere
            line early (Given c{pointPeople = drop 1 (pointPeople c)})
                `shouldSatisfy` notFromThere
            -- another state, that nobody signed for
            line early (Given c{pointCount = 1})
                `shouldBe` Left (ReplayNotVouched [bruno, anna])

    it "is read over the wire by a member with their keys alone" $ do
        Cast{..} <- generate cast
        path <- emptySystemTempFile "kelgroups-checkpoint-wire.db"
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            end = says anna "two" (vouches anna c w)
        kels <-
            openMemberKels (GoingOn "test") nothingInClear (pure (clock w)) path
        started <-
            startFrom kels Nothing Recover (fromJust (copyOf (server end) anna))
        either (error . show) id started
            `shouldBe` chainGroup (chainOf end)
        serving kels $ \srv -> do
            session <- signIn srv (people end Map.! bruno)
            let path' p = "/groups/" <> T.unpack anna <> p
                asked :: String -> IO Value
                asked p = do
                    (status, body) <- getAs srv session (path' p)
                    status `shouldBe` 200
                    pure body
                sends :: String -> Value -> IO (Int, Value)
                sends p = requestWith srv [bearer session] "POST" (path' p) . Just . encode
                fault = field "error" . snd
            asked "/checkpoint" `shouldReturn` Null
            sends "/checkpoint" (encodeCheckpoint c{pointCount = 1})
                >>= (`shouldBe` String "badCheckpoint") . fault
            sends "/checkpoint" (encodeCheckpoint (ok (cutBy anna end)))
                >>= (`shouldBe` String "notVouched") . fault
            sends "/checkpoint" (object [])
                >>= (`shouldBe` String "notDecodable") . fault
            nobody <-
                requestWith srv [] "POST" (path' "/checkpoint") . Just . encode $
                    encodeCheckpoint c
            fault nobody `shouldBe` String "notSignedIn"
            asked "/checkpoint" `shouldReturn` Null
            sends "/checkpoint" (encodeCheckpoint c) >>= (`shouldBe` 200) . fst
            index <- asked ""
            point <- ok . decodeCheckpoint <$> asked "/checkpoint"
            point `shouldBe` c
            field "checkpoint" index `shouldBe` String (pointHead c)
            let news have = do
                    (status, body) <-
                        sends "/news" (object ["have" .= (have :: Map.Map Text Int)])
                    status `shouldBe` 200
                    pure . Map.map eventsOf $ case field "news" body of
                        Object o -> KeyMap.toMapText o
                        other -> error (show other)
            sinceIt <- news (fromEvents point)
            let kels' = ok (standings point >>= (`withNews` sinceIt))
                chain = ok (lineOf (Given point) kels' anna (Group.head (chainOf end)))
            fmap
                (fst . readState)
                (readChain wordsSaid (reader bruno end) kels' Set.empty chain)
                `shouldBe` Right ["one", "two"]
            sum (map length (Map.elems sinceIt)) `shouldBe` 2
            -- the whole of it, to look whether the checkpoint was right
            everything <- news Map.empty
            everything
                `shouldBe` Map.map
                    kelEvents
                    (Map.restrictKeys (hostedKels (server end)) (chainPeople (chainOf end)))
        closeTestKels kels
        removeFile path

    it "goes on only with what its people signed" $ do
        Cast{..} <- generate cast
        let w = says anna "one" world
            c = ok (cutBy anna w)
            news = since (fromEvents c) (says anna "two" (vouches anna c w))
            goes point more = isRight (standings point >>= (`withNews` more))
            with f = c{pointPeople = map f (pointPeople c)}
        goes c news `shouldBe` True
        goes c Map.empty `shouldBe` True
        -- one left out, somebody else's, or somebody with no beginning
        goes c (Map.map (drop 1) news) `shouldBe` False
        goes c (Map.singleton bruno (news Map.! anna)) `shouldBe` False
        goes c (Map.insert bruno [] news) `shouldBe` False
        -- a whole history, under the name of another
        goes c (Map.singleton bruno (news Map.! bruno)) `shouldBe` True
        goes c (Map.singleton carla (news Map.! bruno)) `shouldBe` False
        -- the events after are signed with the keys it names
        goes (with (\s -> s{standingKeys = standingNextKeys s})) news
            `shouldBe` False
        goes (with (\s -> s{standingSn = standingSn s + 1})) news
            `shouldBe` False
        goes (with (\s -> s{standingTip = anna})) news `shouldBe` False

    it "is written in one way, and read back" $ do
        Cast{..} <- generate cast
        let w = does anna (Propose (Grant bruno)) . does anna (Add bruno) $ world
            c = ok (cutBy anna (does anna Present w))
            wire = encodeCheckpoint c
            with f = case wire of
                Object fields -> Object (f fields)
                other -> other
        decodeCheckpoint wire `shouldBe` Right c
        fmap decodeCheckpoint (decode (encode wire)) `shouldBe` Just (Right c)
        decodeCheckpoint (with (KeyMap.insert "more" (toJSON True)))
            `shouldSatisfy` isLeft
        decodeCheckpoint (with (KeyMap.delete "people"))
            `shouldSatisfy` isLeft

    it "is much smaller than the history" $ do
        Cast{..} <- generate cast
        let w = foldr (says anna . T.pack . show) world [1 .. 60 :: Int]
            c = ok (cutBy anna w)
            signed = vouches anna c w
        ( size [] (since Map.empty signed)
            , size [encodeCheckpoint c] (since (fromEvents c) signed)
            )
            `shouldSatisfy` \(long, short) -> short * 5 < long

    it "lets a member forget what they have read" $ do
        Cast{..} <- generate cast
        steps <- generate (vectorOf 12 doing)
        let next = oneMore anna [bruno, carla]
            -- Anna keeps only the last checkpoint she could make
            forgets (w, c) does1 =
                let w' = says anna "here" (next w does1)
                    mine = resumed c w'
                in  (w', fromRight c (cutBy anna mine), hears anna mine)
            begun = says anna "one" world
            run =
                scanl
                    (\(w, c, _) -> forgets (w, c))
                    (begun, ok (cutBy anna begun), Right ["one"])
                    steps
        [heard | (_, _, heard) <- run]
            `shouldBe` [hears anna w | (w, _, _) <- run]
        let (end, c, _) = last run
        -- and has it from nobody
        pointCount c `shouldBe` chainCount (chainOf end)
        Right c `shouldBe` cutBy anna end

    it "still tells a newcomer which admins signed for their keys" $ do
        Cast{..} <- generate cast
        steps <- generate (vectorOf 12 doing)
        let next w (kind, _, n, key) = case kind :: Int of
                0 -> says carla (T.pack (show n)) w
                1 -> replacesKey carla key w
                2 -> says bruno (T.pack (show n)) w
                _ -> says anna (T.pack (show n)) w
            -- let in while there is another admin
            begun =
                says anna "one" . does anna (Add bruno) $
                    promotes anna anna carla (does anna (Add carla) world)
            readsOn word w =
                readOn
                    word
                    wordsSaid
                    (reader bruno w)
                    (hostedKels (server w))
                    Set.empty
                    (chainOf w)
            told = fmap readCountersigned
            forgets (w, c, word, _) does1 =
                let w' = next w does1
                    mine = resumed c w'
                    now = readsOn word mine
                    cut =
                        now
                            >>= first (const NoKeyYet)
                                . checkpointOf
                                    wordsSaid
                                    (hostedKels (server mine))
                                    (chainOf mine)
                in  case (cut, now) of
                        (Right c', Right r) ->
                            (w', c', readCountersigned r, told now)
                        _ -> (w', c, word, told now)
            began = ok (told (reads' bruno begun))
            run =
                scanl
                    forgets
                    (begun, ok (cutBy bruno begun), began, Right began)
                    steps
        began `shouldSatisfy` isJust
        [now | (_, _, _, now) <- run]
            `shouldBe` [told (reads' bruno w) | (w, _, _, _) <- run]

    it "is found true or false by whoever has the history" $ do
        Cast{..} <- generate cast
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            other = ok (cutBy anna (says anna "other" world))
            -- Carla came in after it
            end = says anna "two" . does anna (Add carla) $ vouches anna c w
            finds who =
                checkpointIsTrue
                    wordsSaid
                    (reader who end)
                    (hostedKels (server end))
                    Set.empty
                    (chainOf end)
        map (`finds` c) [anna, bruno, carla]
            `shouldBe` replicate 3 (Right True)
        -- the group is right, and the state that is locked beside it is not
        finds carla c{pointInside = pointInside other} `shouldBe` Right False
        finds carla c{pointCount = 1} `shouldBe` Right False
        -- and so is what is locked, but not what is in clear beside it
        finds carla c{pointPeople = drop 1 (pointPeople c)}
            `shouldBe` Right False
        finds
            carla
            c
                { pointState =
                    (pointState c){groupRoster = Roster [anna, bruno] [bruno]}
                }
            `shouldBe` Right False
        finds carla other `shouldBe` Right False

    it "is held out by a server beside the whole history" $ do
        Cast{..} <- generate cast
        path <- emptySystemTempFile "kelgroups-checkpoint.db"
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            signed = vouches anna c w
            further = says anna "two" signed
            newer = ok (cutBy anna further)
            end = vouches anna newer further
            state = pointState c
            madeUp = c{pointState = state{groupRoster = Roster [bruno, anna] [bruno]}}
            store =
                openMemberKels (GoingOn "test") nothingInClear (pure (clock end)) path
            takes kels world' =
                startFrom
                    kels
                    Nothing
                    Recover
                    (fromJust (copyOf (server world') anna))
        kels <- store
        started <- takes kels end
        either (error . show) id started `shouldBe` chainGroup (chainOf end)
        heldOut kels anna `shouldReturn` Nothing
        -- one that is not of this history, by whoever signed it, or unsigned
        holdOut kels anna madeUp `shouldReturn` Left NotOfThisHistory
        holdOut kels anna c{pointCount = 1}
            `shouldReturn` Left NotOfThisHistory
        holdOut kels bruno c `shouldReturn` Left NotOfThisHistory
        holdOut kels anna (ok (cutBy anna end))
            `shouldReturn` Left (NotSignedBy [anna])
        heldOut kels anna `shouldReturn` Nothing
        holdOut kels anna c `shouldReturn` Right ()
        heldOut kels anna `shouldReturn` Just c
        holdOut kels anna newer `shouldReturn` Right ()
        -- an earlier one changes nothing
        holdOut kels anna c `shouldReturn` Right ()
        heldOut kels anna `shouldReturn` Just newer
        now <- hostedWhole kels
        Map.map kelEvents (hostedKels now)
            `shouldBe` Map.restrictKeys
                (Map.map kelEvents (hostedKels (server end)))
                (chainPeople (chainOf end))
        closeTestKels kels
        again <- store
        heldOut again anna `shouldReturn` Just newer
        closeTestKels again
        removeFile path

    it "is held out as long as it is true, wherever the group has been" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        path <- emptySystemTempFile "kelgroups-checkpoint-moving.db"
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            signed = vouches anna c w
            left = says anna "last" signed
            gone = moves anna secondPlace left
            back =
                moves
                    anna
                    firstPlace
                    (says bruno "two" (replacesKey bruno next arrived))
            arrived =
                gone
                    { server =
                        ok . either (Left . show) (Right . startedHosted) $
                            startGroup
                                testKey
                                (clock gone)
                                (Just secondPlace)
                                Continue
                                nowhere
                                (whole gone)
                    }
            whole v = fromJust (copyOf (server v) anna)
            newIn v =
                concat
                    ( Map.elems
                        ( since
                            (Map.map (subtract 1 . length . kelEvents) (hostedKels (server v)))
                            gone
                        )
                    )
            store = opened (GoingOn "test")
            opened how = openMemberKels how nothingInClear (pure (clock back)) path
            start kels at how v =
                either (error . show) (const ()) <$> startFrom kels at how (whole v)
            trueStill kels = do
                Hosted{hostedKels, hostedChains} <- hostedWhole kels
                heldOut kels anna `shouldReturn` Just c
                fits hostedKels (hostedChains Map.! anna) c `shouldBe` Right ()
        -- taken over from a server that is no more, and held out here
        kels <- store
        start kels Nothing Recover left
        holdOut kels anna c `shouldReturn` Right ()
        trueStill kels
        -- the group leaves, and comes back with more and with another key
        forM_ (newIn left) $ admitAction kels
        (`movedAway` anna) <$> hostedWhole kels
            `shouldReturn` Just secondPlace
        trueStill kels
        start kels (Just firstPlace) Continue back
        (`movedAway` anna) <$> hostedWhole kels `shouldReturn` Nothing
        trueStill kels
        closeTestKels kels
        again <- store
        trueStill again
        closeTestKels again
        -- one that is damaged is let go by who checks, and the group is served
        -- all the same
        withConnection path $ \conn ->
            execute
                conn
                "UPDATE group_checkpoint SET checkpoint = ?"
                ( Only
                    ( TE.decodeUtf8
                        (LB.toStrict (encode (encodeCheckpoint c{pointCount = 1})))
                    )
                )
        after <- opened (Checking "test")
        heldOut after anna `shouldReturn` Nothing
        holdOut after anna c `shouldReturn` Right ()
        trueStill after
        closeTestKels after
        removeFile path

    it "signed by an admin it makes up is not held out" $ do
        Cast{..} <- generate cast
        path <- emptySystemTempFile "kelgroups-checkpoint-made-up.db"
        let w = says bruno "one" . does anna (Add bruno) $ world
            state = pointState (ok (cutBy anna w))
            his =
                (ok (cutBy anna w))
                    { pointState = state{groupRoster = Roster [bruno, anna] [bruno]}
                    }
            -- a member of the group, but no admin of it, cannot sign at all;
            -- so the server is asked with the signature of the true one
            signed = vouches anna his w
        kels <-
            openMemberKels (GoingOn "test") nothingInClear (pure (clock w)) path
        _ <-
            startFrom
                kels
                Nothing
                Recover
                (fromJust (copyOf (server signed) anna))
        holdOut kels anna his `shouldReturn` Left NotOfThisHistory
        let withHer = his{pointState = state{lastTime = 0}}
            deceived = vouches anna withHer w
        closeTestKels kels
        removeFile path
        fits (hostedKels (server deceived)) (chainOf deceived) withHer
            `shouldBe` Left NotOfThisHistory
  where
    firstPlace = ok (address "here.example")
    secondPlace = ok (address "there.example")
    moves who to w = does who (Approve (Group.head (chainOf p))) p
      where
        p = does who (Propose (MoveTo to testKey)) w
    refusal = either Just (const Nothing)
    notFromThere = \case
        Left (ReplayNotFromThere _) -> True
        _ -> False
    eventsOf = \case
        Array es -> map (ok . decodeSignedEvent) (toList es)
        other -> error (show other)
    field k = \case
        Object o -> fromMaybe Null (KeyMap.lookup k o)
        _ -> Null
