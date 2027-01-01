{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : PiecesSpec
Description : A history read some actions at a time
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

Whoever reads a group a piece at a time, and lets each piece go once it is read,
comes to the same as who reads all of it at once: also who came in after the
first pieces, was put out and let in again, or was given a wrong key.
-}
module PiecesSpec (spec) where

import Data.Aeson (Value (..), encode, object, (.=))
import Data.Aeson.KeyMap qualified as KeyMap
import Data.Aeson.Types (parseMaybe)
import Data.Foldable (toList)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust, isJust, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import GroupFixtures (closeTestKels)
import KelGroups.Checkpoint (standings, withNews)
import KelGroups.Copy (How (..), copyOf)
import KelGroups.Group hiding (Chain, head)
import KelGroups.Group qualified as Group
import KelGroups.Kel (Standing (..), kelEvents)
import KelGroups.Kel.Codec (decodeSignedEvent)
import KelGroups.Kel.Store
    ( Opening (GoingOn)
    , openMemberKels
    , startFrom
    )
import KelGroups.Pieces
import KelGroups.Reading
import KelGroups.Replay (From (..), lineOf)
import Keri.Event (eventSequenceNumber)
import Keri.Kel (SignedEvent (..))
import LockedGroupSpec hiding (spec)
import MemberKelFixtures (genKeySetSized)
import ServerFixtures (bearer, requestWith, serving, signIn)
import System.Directory (removeFile)
import System.IO.Temp (emptySystemTempFile)
import Test.Hspec (Spec, describe, it, shouldBe, shouldSatisfy)
import Test.QuickCheck
    ( choose
    , conjoin
    , counterexample
    , forAllBlind
    , generate
    , vectorOf
    , (===)
    )

type Words' = ([Text], [Text])

{- | What this member comes to with never more than about so many actions at once,
and how many pieces it took.
-}
inPieces
    :: Int
    -> Text
    -> World
    -> Either Stopped (Reading Words', [Checkpoint])
inPieces most who w = go Nothing Nothing Set.empty [] most
  where
    chain = chainOf w
    g = chainId chain
    me = reader who w
    told =
        mapMaybe
            (parseMaybe decodeKeyTold . encodeKeyTold)
            (keysTold who chain)
    before = keysFrom me g told
    go point signedFor checks done n =
        case pieceOf (hostedKels (server w)) chain have n of
            Nothing -> do
                r <- reads'' me (since have) (Group.head chain)
                pure (r, reverse done)
            Just Piece{pieceEnd, pieceEvents} -> do
                r <- reads'' me{readerFound = before} pieceEvents pieceEnd
                let (kels, line) = line' pieceEvents pieceEnd
                case checkpointOf wordsSaid kels line r of
                    -- the next action makes the key: it goes with this piece
                    Left KeyToMake -> go point signedFor checks done (n + 1)
                    Left other -> error (show other)
                    Right c -> go (Just c) (readCountersigned r) (readChecked r) (c : done) most
      where
        have = maybe Map.empty lastOf point
        line' news end =
            let kels = ok (maybe (Right Map.empty) standings point >>= (`withNews` news))
            in  (kels, ok (lineOf (maybe Founding Own point) kels g end))
        reads'' by news end =
            let (kels, line) = line' news end
            in  readOn signedFor wordsSaid by kels checks line
    lastOf c =
        Map.fromList
            [(standingPrefix s, toInteger (standingSn s)) | s <- pointPeople c]
    since have =
        Map.filter (not . null) $
            Map.mapWithKey
                ( \x kel ->
                    filter
                        ( (> Map.findWithDefault (-1) x have)
                            . toInteger
                            . eventSequenceNumber
                            . event
                        )
                        (kelEvents kel)
                )
                (Map.restrictKeys (hostedKels (server w)) (chainPeople chain))

-- | What a reading says, without the actions it says it of.
says'
    :: Either Stopped (Reading Words')
    -> Either Stopped (Words', Group, [Text], Bool, Maybe Countersigned)
says' = fmap $ \Reading{..} ->
    ( readState
    , readGroup
    , map heldAt (take 1 readKeys)
    , lastGood
    , readCountersigned
    )

spec :: Spec
spec = describe "a history read in pieces" $ do
    it "comes to the same as the whole, for every member"
        $ forAllBlind
            ( (,,)
                <$> cast
                <*> (choose (0, 25) >>= (`vectorOf` doing))
                <*> choose (1, 9)
            )
        $ \(Cast{..}, before, most) ->
            let next = oneMore anna [bruno, carla]
                w = says anna "here" (foldl next world before)
            in  conjoin
                    [ counterexample (T.unpack who) $
                        says' (fst <$> inPieces most who w) === says' (reads' who w)
                    | who <- groupMembers' w
                    ]

    it "is read by who came in after the first pieces" $ do
        Cast{..} <- generate cast
        next <- generate (genKeySetSized 1)
        let early =
                foldl
                    (\x n -> says anna ("early " <> T.pack (show n)) x)
                    world
                    [1 :: Int .. 6]
            w =
                says carla "three"
                    . does anna (Add carla)
                    . says bruno "two"
                    . replacesKey bruno next
                    . says bruno "one"
                    . does anna (Add bruno)
                    $ early
            (r, points) = either (error . show) id (inPieces 3 carla w)
        says' (Right r) `shouldBe` says' (reads' carla w)
        length points `shouldSatisfy` (> 2)
        -- every one of them is what the others make there
        map (Just . (\c -> c{pointInside = ""})) points
            `shouldBe` map (cutAt (hostedKels (server w)) (chainOf w) . pointCount) points
        -- and with no key found beforehand the first is not read
        let Piece{pieceEnd, pieceEvents} =
                fromJust (pieceOf (hostedKels (server w)) (chainOf w) Map.empty 3)
            kels = ok (withNews Map.empty pieceEvents)
            line = ok (lineOf Founding kels anna pieceEnd)
            alone = readChain wordsSaid (reader carla w) kels Set.empty line
        either Just (const Nothing) alone `shouldBe` Just NoKeyYet

    it
        "is given by the server, with the changes of key, to who asks for so many"
        $ do
            Cast{..} <- generate cast
            path <- emptySystemTempFile "kelgroups-pieces-wire.db"
            let w =
                    foldl
                        (\x n -> says anna (T.pack (show n)) x)
                        (says bruno "one" (does anna (Add bruno) world))
                        [1 :: Int .. 5]
            kels <-
                openMemberKels (GoingOn "test") nothingInClear (pure (clock w)) path
            started <-
                startFrom kels Nothing Recover (fromJust (copyOf (server w) anna))
            either (error . show) id started `shouldBe` chainGroup (chainOf w)
            serving kels $ \srv -> do
                session <- signIn srv (people w Map.! bruno)
                let asked =
                        requestWith
                            srv
                            [bearer session]
                            "POST"
                            ("/groups/" <> T.unpack anna <> "/news")
                            . Just
                            . encode
                            . object
                    part name = \case
                        Object o -> KeyMap.lookup name o
                        _ -> Nothing
                    eventsOf = \case
                        Just (Object o) -> Map.map listOf (KeyMap.toMapText o)
                        other -> error (show other)
                    listOf = \case
                        Array es -> map (either error id . decodeSignedEvent) (toList es)
                        other -> error (show other)
                    none = Map.empty :: Map.Map Text Int
                    Piece{pieceEnd, pieceEvents} =
                        fromJust (pieceOf (hostedKels (server w)) (chainOf w) Map.empty 3)
                (status, body) <-
                    asked ["have" .= none, "most" .= (3 :: Int), "keys" .= True]
                status `shouldBe` 200
                part "cut" body `shouldBe` Just (String pieceEnd)
                part "head" body `shouldBe` Just (String (Group.head (chainOf w)))
                eventsOf (part "news" body) `shouldBe` pieceEvents
                part "keys" body
                    `shouldBe` Just
                        (Array (foldMap (pure . encodeKeyTold) (keysTold bruno (chainOf w))))
                -- the rest is answered as ever, to who asks for as many or for all
                (_, unasked) <- asked ["have" .= none, "most" .= (3 :: Int)]
                part "keys" unasked `shouldBe` Nothing
                (_, all') <-
                    asked ["have" .= none, "most" .= (100 :: Int), "keys" .= True]
                part "cut" all' `shouldBe` Nothing
                (_, whole) <- asked ["have" .= none]
                part "news" all' `shouldBe` part "news" whole
                isJust (part "news" whole) `shouldBe` True
                (none', _) <- asked ["have" .= none, "most" .= (0 :: Int)]
                none' `shouldBe` 400
                (more, _) <- asked ["have" .= none, "other" .= True]
                more `shouldBe` 400
            closeTestKels kels
            removeFile path
