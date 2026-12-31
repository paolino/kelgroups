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

import Data.Aeson (Value (..), decode, encode, toJSON)
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KeyMap
import Data.ByteString.Lazy qualified as LB
import Data.Either (isLeft)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import GroupFixtures (testKey)
import KelGroups.Address (address)
import KelGroups.Checkpoint
import KelGroups.Copy
import KelGroups.Group hiding (Chain, head)
import KelGroups.Group qualified as Group
import KelGroups.Kel
    ( fromStanding
    , kelEvents
    , rotate
    , standingPrefix
    , tip
    )
import KelGroups.Kel.Store
    ( admitAction
    , closeMemberKels
    , hostedNow
    , openMemberKels
    , startFrom
    )
import KelGroups.Reading
import Keri.Event (Event (Inception, Rotation), eventPrefix)
import Keri.Kel (SignedEvent (..))
import LockedGroupSpec hiding (spec)
import MemberKelFixtures (genKeySetSized)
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

-- | On a server that has nothing, by whoever runs it.
given :: Checkpoint -> World -> Either StartRefusal World
given c w = do
    Started{startedHosted} <-
        startGroup testKey (clock w) Nothing Recover nowhere (shortened c w)
    pure w{server = startedHosted}

{- | The same, where whoever only waits to be let in has gone too, on their own:
they are not in a checkpoint.
-}
resumed :: Checkpoint -> World -> World
resumed c w =
    there{server = h{hostedKels = Map.union (hostedKels h) waiting}}
  where
    there = ok (given c w)
    h = server there
    waiting =
        Map.withoutKeys (hostedKels (server w)) (chainPeople (chainOf w))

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

shortened :: Checkpoint -> World -> Copy
shortened c = fromJust . copySince c . whole

whole :: World -> Copy
whole w = fromJust (copyOf (server w) (chainId (chainOf w)))

size :: Copy -> Int
size = fromIntegral . LB.length . encodingToLazyByteString . encodeCopy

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
        refusal (given c w) `shouldBe` Just (NotVouched [bruno, anna])
        refusal (given c one) `shouldBe` Just (NotVouched [bruno])
        refusal (given c (vouches anna c one))
            `shouldBe` Just (NotVouched [bruno])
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
        (size (whole signed), size (shortened c signed))
            `shouldSatisfy` \(long, short) -> short * 5 < long

    it "comes to a server at the address its admins say" $ do
        Cast{..} <- generate cast
        let here = ok (address "groups.example.org")
            w = says anna "one" world
            c = ok (cutBy anna w)
            copy = shortened c (vouches anna c w)
            start on = startGroup testKey (clock w) (Just here) Continue on copy
            waiting = startedHosted (ok (start nowhere))
            there =
                ok
                    ( signs
                        anna
                        (Come here testKey)
                        noLocking
                        (vouches anna c w){server = waiting}
                    )
        Map.elems (hostedWaits waiting) `shouldBe` [here]
        Map.elems (hostedWaits (server there)) `shouldBe` []
        hears anna (says anna "two" there) `shouldBe` Right ["one", "two"]

    it "comes back to a server it left, that sees it is the same" $ do
        Cast{..} <- generate cast
        let old = says anna "one" world
            w = says anna "two" old
            c = ok (cutBy anna old)
            later = ok (cutBy anna w)
            back here point end =
                startGroup
                    testKey
                    (clock end)
                    (Just (ok (address "groups.example.org")))
                    Continue
                    here
                    (shortened point (vouches anna point end))
            moved =
                (server w)
                    { hostedLeft = Set.singleton anna
                    , hostedWaits = Map.singleton anna elsewhere
                    }
            elsewhere = ok (address "other.example.org")
            -- and loses nothing of what it had
            kept point = do
                Started{startedHosted, startedDrops} <- back moved point w
                pure (startedDrops, chainCheckpoint <$> hostedChains startedHosted)
        kept c `shouldBe` Right ([], Map.singleton anna Nothing)
        kept later `shouldBe` Right ([], Map.singleton anna Nothing)
        -- it cannot say so of one made after all that it has
        let further = says anna "three" w
        fmap (const ()) (back moved (ok (cutBy anna further)) further)
            `shouldBe` Left LacksRecorded
        -- nor takes one that parts from it
        let other = says anna "four" old
        fmap (const ()) (back moved c other) `shouldBe` Left (Diverges anna)

    it "is not taken for this group when somebody has made it up" $ do
        Cast{..} <- generate cast
        let w = says bruno "one" . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            state = pointState c
            -- the true last action, and beside it a group that is Bruno's
            his = c{pointState = state{groupRoster = Roster [bruno, anna] [bruno]}}
            h = server w
            alone =
                w
                    { server =
                        h
                            { hostedChains =
                                Map.singleton anna (fromCheckpoint his)
                            , hostedKels =
                                Map.fromList
                                    [ (standingPrefix s, ok (fromStanding s))
                                    | s <- pointPeople his
                                    ]
                            }
                    }
            copy = whole (vouches bruno his alone)
            here = ok (address "groups.example.org")
            left =
                h
                    { hostedWaits = Map.singleton anna here
                    , hostedLeft = Set.singleton anna
                    }
            start on = startGroup testKey (clock w) (Just here) Continue on copy
        -- who never had the group cannot tell
        either Just (const Nothing) (start nowhere) `shouldBe` Nothing
        -- who had it can
        either Just (const Nothing) (start left)
            `shouldBe` Just (Diverges anna)

    it "is there when the server starts again" $ do
        Cast{..} <- generate cast
        path <- emptySystemTempFile "kelgroups-checkpoint.db"
        let w =
                says anna "one" . removes anna bruno . does anna (Add bruno) $ world
            c = ok (cutBy anna w)
            signed = vouches anna c w
            store = openMemberKels nothingInClear (pure (clock w)) path
            served h = signed{server = h}
            events h who = kelEvents (hostedKels h Map.! who)
        kels <- store
        started <- startFrom kels Nothing Recover (shortened c signed)
        either (error . show) id started
            `shouldBe` chainGroup (chainOf signed)
        now <- hostedNow kels
        hears anna (served now) `shouldBe` Right ["one"]
        -- Bruno did nothing since: of him there is the checkpoint alone
        length (events now bruno) `shouldBe` 0
        [() | SignedEvent{event = Inception{}} <- events now anna]
            `shouldBe` []
        closeMemberKels kels
        again <- store
        hostedNow again `shouldReturn` now
        -- and it goes on
        let next = says anna "two" (served now)
            newest = last (kelEvents (hostedKels (server next) Map.! anna))
        admitted <- admitAction again newest
        fmap admittedHead admitted
            `shouldBe` Right (Group.head (chainOf next))
        hostedNow again `shouldReturn` server next
        closeMemberKels again
        removeFile path
  where
    refusal = either Just (const Nothing)
