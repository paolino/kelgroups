{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : MoveSpec
Description : The admins move a group to another server
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The model's @PlaceExample@ with real keys and signatures, then the same on
a stored server: a group closes with the vote that moves it, continues at
the voted address, waits anywhere else, and starts there only as a
recovery.
-}
module MoveSpec (spec) where

import Control.Exception (IOException, SomeException, throwIO, try)
import Control.Monad (forM_, void)
import Data.Aeson (Value (..), decode, encode, object, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KM
import Data.Either (isLeft)
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust, isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Database.SQLite.Simple (execute_, withConnection)
import GroupFixtures
    ( actWith
    , closeTestKels
    , openTestKels
    , testKey
    , testTime
    )
import KelGroups.Address (Address, address, addressText)
import KelGroups.App (noApp)
import KelGroups.Copy
    ( Copy (..)
    , How (..)
    , StartRefusal (..)
    , Started (..)
    , copyOf
    , decodeCopy
    , encodeCopy
    , putAway
    , startGroup
    )
import KelGroups.Group
    ( Admitted (..)
    , Config (..)
    , GroupRefusal (..)
    , Hosted (..)
    , Mutation (..)
    , Payload (..)
    , Proposal (..)
    , Roster (..)
    , ThresholdRule (..)
    , actionAnchor
    , admit
    , chainActions
    , chainGroup
    , groupRoster
    , movedAway
    , noLocking
    , proposals
    )
import KelGroups.Group qualified as Group
import KelGroups.Kel (KelRefusal (..), replayKel)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store
    ( MemberKels
    , StoreRefusal (..)
    , admitAction
    , hostedWhole
    , startFrom
    , startOver
    , submitMemberEvent
    )
import Keri.Event (eventDigest)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures
    ( Chain (..)
    , genKeySet
    , rotateChain
    , startChain
    , startIn
    )
import MemberKelStoreSpec (dumpTables, withDb)
import ServerFixtures
    ( Srv
    , getSigned
    , hostName
    , request
    , requestWith
    , withServer
    , withoutSaid
    )
import Test.Hspec
    ( Spec
    , describe
    , expectationFailure
    , it
    , shouldBe
    , shouldReturn
    , shouldSatisfy
    )
import Test.QuickCheck (generate)

-- --------------------------------------------------------
-- People and servers
-- --------------------------------------------------------

at :: Text -> Address
at = either (error . show) id . address

there, elsewhere :: Address
there = at "there.example"
elsewhere = at "elsewhere.example:8443"

{- | Silence and waiting are 400 seconds, and a signed time may be 300
behind the clock.
-}
settings :: Config
settings = Config 400 400 (AtLeast 1 2) 1

-- | What a server holds, and everybody's keys.
data World = World
    { server :: Hosted
    , people :: Map Text Chain
    }

data Cast = Cast
    { alice :: Text
    , bob :: Text
    , world :: World
    -- ^ Alice founded the group at 0 and added Bob
    }

none :: Hosted
none = Hosted Map.empty Map.empty Map.empty Map.empty Set.empty

hosting :: Chain -> Hosted -> Hosted
hosting c h = case chEvents c of
    e : es -> case replayKel e es of
        Right kel ->
            h{hostedKels = Map.insert (chPrefix c) kel (hostedKels h)}
        Left r -> error (show r)
    [] -> error "no events"

cast :: IO Cast
cast = castAt 0

-- | Everything at this time.
castAt :: Integer -> IO Cast
castAt t = generate $ do
    a <- startChain <$> genKeySet <*> genKeySet
    b <- startIn (chPrefix a) <$> genKeySet <*> genKeySet
    let alice = chPrefix a
        bob = chPrefix b
        w0 =
            World
                { server = hosting a (hosting b none)
                , people = Map.fromList [(alice, a), (bob, b)]
                }
        world =
            ok (does t alice (Genesis settings testKey) w0)
                `andThen` does t alice (Add bob)
    pure Cast{..}

ok :: (Show e) => Either e a -> a
ok = either (error . ("setup refused: " <>) . show) id

andThen :: (Show e) => a -> (a -> Either e b) -> b
andThen w f = ok (f w)

-- | The group of the only founder among the people.
theGroup :: World -> Text
theGroup = fst . fromJust . Map.lookupMin . hostedChains . server

-- | What a member signs on what the server has.
signed :: Integer -> Text -> Payload -> World -> (SignedEvent, Chain)
signed t who pl World{server, people} =
    actWith [actionAnchor t place pl noLocking] (people Map.! who)
  where
    place = case (pl, Map.lookupMin (hostedChains server)) of
        (Genesis{}, _) -> Nothing
        (_, Just (g, chain)) -> Just (g, Group.head chain)
        _ -> Nothing

does
    :: Integer -> Text -> Payload -> World -> Either GroupRefusal World
does t who pl w = do
    let (se, c) = signed t who pl w
    Admitted{admittedState} <- admit testKey t (server w) se
    pure w{server = admittedState, people = Map.insert who c (people w)}

{- | The world with the group moved here, and every event of it in an order
a server takes: the first ones of everybody, then the actions.
-}
movedTo
    :: Address -> Integer -> Cast -> (World, [SignedEvent], [SignedEvent])
movedTo to t Cast{alice, world} =
    ( gone
    , [e | c <- Map.elems (people gone), e <- take 1 (chEvents c)]
    , map Group.signed . chainActions $
        hostedChains (server gone) Map.! theGroup gone
    )
  where
    gone = alone t alice (MoveTo to testKey) world

-- | Only what the server answers.
answer
    :: Integer -> Text -> Payload -> World -> Either GroupRefusal ()
answer t who pl = void . does t who pl

-- | Propose and approve, both by this admin, who is the only one present.
alone :: Integer -> Text -> Mutation -> World -> World
alone t who m w =
    let w' = ok (does t who (Propose m) w)
    in  ok (does t who (Approve (opened w')) w')

-- | The id of the last proposal opened.
opened :: World -> Text
opened w =
    proposalId . last . proposals . chainGroup $
        hostedChains (server w) Map.! theGroup w

recorded :: World -> Int
recorded w =
    length . chainActions $ hostedChains (server w) Map.! theGroup w

leftFor :: World -> Maybe Address
leftFor w = movedAway (server w) (theGroup w)

-- | The copy a member downloads.
copied :: World -> Copy
copied w = fromJust (copyOf (server w) (theGroup w))

-- | Start a copy at 9000 on this server, reached at this address.
starting
    :: Hosted -> Address -> How -> Copy -> Either StartRefusal Hosted
starting h here how c =
    startedHosted <$> startGroup testKey 9000 (Just here) how h c

-- --------------------------------------------------------
-- Checks
-- --------------------------------------------------------

spec :: Spec
spec = describe "Moving a group" $ do
    describe "closing" $ do
        it "closes with the vote: nothing more is recorded, not even presence" $ do
            Cast{..} <- cast
            leftFor world `shouldBe` Nothing
            let gone = alone 1 alice (MoveTo there testKey) world
            leftFor gone `shouldBe` Just there
            forM_ [App "x", Present, Leave] $ \pl ->
                answer 2 bob pl gone `shouldBe` Left (MovedAway there)

        it "tells a stranger nothing" $ do
            Cast{..} <- cast
            let gone = alone 1 alice (MoveTo there testKey) world
            c <- generate $ startIn (theGroup gone) <$> genKeySet <*> genKeySet
            let w =
                    gone
                        { server = hosting c (server gone)
                        , people = Map.insert (chPrefix c) c (people gone)
                        }
            answer 2 (chPrefix c) Present w `shouldBe` Left NotAMember

        it
            "waits when it is decided while somebody is silent, and ends with a bare presence"
            $ do
                Cast{..} <- cast
                let two = alone 0 alice (Grant bob) world
                    -- Bob is silent from 401; decided at 500, due at 500+300+400
                    waiting = alone 500 alice (MoveTo there testKey) two
                admins
                    ( groupRoster
                        (chainGroup (hostedChains (server two) Map.! theGroup two))
                    )
                    `shouldSatisfy` ((== 2) . length)
                leftFor waiting `shouldBe` Nothing
                answer 1199 alice (App "x") waiting `shouldBe` Right ()
                answer 1200 alice (App "x") waiting
                    `shouldBe` Left (MovedAway there)
                answer 1200 bob Leave waiting `shouldBe` Left (MovedAway there)
                let closed = ok (does 1200 bob Present waiting)
                leftFor closed `shouldBe` Just there
                answer 1200 alice Present closed
                    `shouldBe` Left (MovedAway there)

        it "stops waiting when the silent admin comes back" $ do
            Cast{..} <- cast
            let two = alone 0 alice (Grant bob) world
                back =
                    alone 500 alice (MoveTo there testKey) two
                        `andThen` does 600 bob Present
                        `andThen` does 900 bob Present
                        `andThen` does 900 alice Present
            answer 1200 alice (App "x") back `shouldBe` Right ()

        it "refuses a move to where the group already is" $ do
            Cast{..} <- cast
            let new = ok (starting none there Continue (copied moved'))
                moved' = alone 1 alice (MoveTo there testKey) world
            answer
                9000
                alice
                (Propose (MoveTo there testKey))
                moved'{server = new}
                `shouldBe` Left AlreadyThere

    describe "starting" $ do
        it "goes on at the voted address with the same head" $ do
            Cast{..} <- cast
            let gone = alone 1 alice (MoveTo there testKey) world
                new = ok (starting none there Continue (copied gone))
            Group.head (hostedChains new Map.! theGroup gone)
                `shouldBe` Group.head
                    (hostedChains (server gone) Map.! theGroup gone)
            answer 9000 bob (App "x") gone{server = new} `shouldBe` Right ()

        it "waits anywhere else, and starts there only as a recovery" $ do
            Cast{..} <- cast
            let gone = alone 1 alice (MoveTo there testKey) world
                waitsFor how to c =
                    Map.lookup (theGroup gone) . hostedWaits
                        <$> starting none to how c
            waitsFor Continue elsewhere (copied gone)
                `shouldBe` Right (Just elsewhere)
            waitsFor Continue there (copied world)
                `shouldBe` Right (Just there)
            waitsFor Recover elsewhere (copied gone)
                `shouldBe` Right Nothing
            waitsFor Recover there (copied world)
                `shouldBe` Right Nothing

        it "does not continue a server without an address" $ do
            Cast{..} <- cast
            void (startGroup testKey 9000 Nothing Continue none (copied world))
                `shouldBe` Left (NotMovedHere Nothing)

        it "refuses a copy with something missing or changed" $ do
            Cast{..} <- cast
            let c@Copy{copyKels} = copied (alone 1 alice (MoveTo there testKey) world)
                refused c' =
                    void (starting none there Recover c')
                        `shouldSatisfy` isLeft
                only n = c{copyKels = [k | (i, k) <- zip [0 :: Int ..] copyKels, i /= n]}
            forM_ [0, 1] $ refused . only
            -- the last action of Alice, signed for another payload
            let (forged, _) = signed 1 alice Leave world
                short = [k | k <- copyKels, eventsBy alice k]
                cut = map init short <> [k | k <- copyKels, not (eventsBy alice k)]
            refused
                c
                    { copyKels =
                        map (<> [forged{signatures = []}]) (take 1 cut) <> drop 1 cut
                    }
            refused c{copyKels = copyKels <> take 1 copyKels}
            refused c{copyGroup = bob}

        it
            "refuses a group that is served here, a second start and a copy of the future"
            $ do
                Cast{..} <- cast
                let gone = alone 1 alice (MoveTo there testKey) world
                    new = ok (starting none there Continue (copied gone))
                void (starting (server world) there Continue (copied gone))
                    `shouldBe` Left StillServed
                -- whoever runs it gives it nothing new
                starting new there Recover (copied gone) `shouldBe` Right new
                void (startGroup testKey 0 (Just there) Continue none (copied gone))
                    `shouldBe` Left CopyAhead

        it
            "is not stopped by an identity hosted there beforehand with other keys"
            $ do
                Cast{..} <- cast
                next <- generate genKeySet
                let gone = alone 1 alice (MoveTo there testKey) world
                    fresh = (people world Map.! bob)
                    first' = fresh{chEvents = take 1 (chEvents fresh)}
                    squatted =
                        hosting (snd (rotateChain next first')) none
                    new = ok (starting squatted there Continue (copied gone))
                hostedKels new `shouldBe` hostedKels (server gone)

        it "comes back to the first server and goes on from what that had" $ do
            Cast{..} <- cast
            let gone = alone 1 alice (MoveTo there testKey) world
                new = gone{server = ok (starting none there Continue (copied gone))}
                again = alone 9000 alice (MoveTo elsewhere testKey) new
                home' = ok (starting (server gone) elsewhere Continue (copied again))
            recorded again{server = home'} `shouldBe` recorded again
            answer 9000 bob Present again{server = home'} `shouldBe` Right ()
            -- a copy that is behind is refused, and so is one that parted
            void (starting (server gone) elsewhere Continue (copied world))
                `shouldBe` Left LacksRecorded
            let parted = ok (does 1 bob (App "other") world)
                parted' = alone 1 alice (MoveTo elsewhere testKey) parted
            void (starting (server gone) elsewhere Continue (copied parted'))
                `shouldSatisfy` isLeft

        it "tells nothing of this server to somebody without the history" $ do
            Cast{..} <- cast
            let gone = alone 1 alice (MoveTo there testKey) world
                nothing = Copy (theGroup gone) []
            -- made for the group by somebody it never knew
            c <- generate $ startIn (theGroup gone) <$> genKeySet <*> genKeySet
            forM_ [nothing, nothing{copyKels = [chEvents c]}] $ \asked ->
                forM_ [server world, server gone] $ \held -> do
                    void (starting none elsewhere Continue asked)
                        `shouldSatisfy` isLeft
                    void (starting held elsewhere Continue asked)
                        `shouldBe` void (starting none elsewhere Continue asked)

        it "is written and read back the same" $ do
            Cast{..} <- cast
            let c = copied (alone 1 alice (MoveTo there testKey) world)
            (fmap decodeCopy . decode . encodingToLazyByteString . encodeCopy) c
                `shouldBe` Just (Right c)

    describe "a server that lost actions" $ do
        it
            "is given them back, whatever it serves meanwhile, and takes none away"
            $ do
                Cast{..} <- cast
                let late = ok (does 5 bob (App "x") world >>= does 6 alice (App "y"))
                    given = ok (starting (server world) there Recover (copied late))
                    of' h = hostedChains h Map.! theGroup world
                length (chainActions (of' given))
                    `shouldBe` length (chainActions (of' (server world))) + 2
                movedAway given (theGroup world) `shouldBe` Nothing
                given `shouldBe` server late
                -- it still takes what comes next, and gives nothing up for less
                void
                    (does 7 bob (App "z") world{server = given, people = people late})
                    `shouldBe` Right ()
                void (starting (server late) there Recover (copied world))
                    `shouldBe` Left LacksRecorded
                -- a member cannot do it in place of whoever runs the server
                void (starting (server world) there Continue (copied late))
                    `shouldBe` Left StillServed

        it "does not choose between two histories" $ do
            Cast{..} <- cast
            let one = ok (does 5 bob (App "x") world)
                other = ok (does 5 alice (App "y") world)
            void (starting (server one) there Recover (copied other))
                `shouldSatisfy` \case Left (Diverges _) -> True; _ -> False

        it
            "starts over from the history the admins choose, and waits for them"
            $ do
                Cast{..} <- cast
                let two = alone 0 alice (Grant bob) world
                    -- the group came here once, by a vote
                    asked = ok (does 1 alice (Propose (MoveTo there testKey)) two)
                    moved = ok (does 1 bob (Approve (opened asked)) asked)
                    chosen = copied moved
                    gid' = theGroup moved
                    said t x w = does t x (Come there testKey) w
                -- a start serves it: its history puts it here
                hostedWaits (ok (starting none there Continue chosen))
                    `shouldBe` Map.empty
                -- not over what the server has
                void (starting (server two) there Over chosen)
                    `shouldBe` Left StillServed
                let (empty, gone) = putAway gid' (server two)
                    over = ok (starting empty there Over chosen)
                    w = moved{server = over}
                length gone `shouldSatisfy` (>= 2)
                Map.lookup gid' (hostedChains empty) `shouldBe` Nothing
                Map.lookup gid' (hostedWaits over) `shouldBe` Just there
                void (does 9 alice (App "z") w)
                    `shouldSatisfy` either (const True) (const False)
                let first' = ok (said 9 alice w)
                Map.lookup gid' (hostedWaits (server first')) `shouldBe` Just there
                let both = ok (said 9 bob first')
                Map.lookup gid' (hostedWaits (server both)) `shouldBe` Nothing
                void (does 10 bob (App "z") both) `shouldBe` Right ()
                void (said 10 bob both)
                    `shouldSatisfy` either (const True) (const False)

    describe "a stored server" $ do
        it "hands over what it puts away, and keeps the start over a restart" $ do
            Cast{..} <- cast
            let late = ok (does 5 bob (App "x") world)
                other = ok (does 5 alice (App "y") world)
                g = theGroup world
            withDb $ \path -> do
                kept <- newIORef Nothing
                before <- withStore path $ \kels -> do
                    replay kels late
                    -- where it cannot be kept, nothing goes
                    r <-
                        try
                            ( startOver
                                kels
                                there
                                (const (throwIO (userError "full")))
                                (copied other)
                            )
                    either (\e -> Just (e :: IOException)) (const Nothing) r
                        `shouldSatisfy` isJust
                    Map.lookup g . hostedChains <$> hostedWhole kels
                        `shouldReturn` Map.lookup g (hostedChains (server late))
                    startOver kels there (writeIORef kept . Just) (copied other)
                        >>= (`shouldSatisfy` either (const False) (const True))
                    hostedWhole kels
                readIORef kept `shouldReturn` Just (copied late)
                Map.lookup g (hostedChains before)
                    `shouldBe` Map.lookup g (hostedChains (server other))
                Map.lookup g (hostedWaits before) `shouldBe` Just there
                withStore path hostedWhole `shouldReturn` before

        it "keeps a started group over a restart, with its other groups" $ do
            one <- cast
            other <- cast
            let gone = alone 1 (alice one) (MoveTo there testKey) (world one)
            withDb $ \path -> do
                before <- withStore path $ \kels -> do
                    replay kels (world other)
                    startFrom kels (Just there) Continue (copied gone)
                        >>= (`shouldSatisfy` either (const False) (const True))
                    hostedWhole kels
                Map.size (hostedChains before) `shouldBe` 2
                withStore path $ \kels -> do
                    hostedWhole kels `shouldReturn` before
                    let (se, _) = signed 9000 (bob one) (App "x") gone
                    admitAction kels se
                        >>= (`shouldSatisfy` either (const False) (const True))

        it "keeps a closed group closed over a restart, new keys included" $ do
            Cast{..} <- cast
            next <- generate genKeySet
            let gone = alone 1 alice (MoveTo there testKey) world
                (turned, _) = rotateChain next (people gone Map.! bob)
            withDb $ \path -> do
                withStore path $ \kels -> do
                    startFrom kels Nothing Recover (copied world)
                        >>= (`shouldSatisfy` either (const False) (const True))
                    pure ()
                rows <- withConnection path dumpTables
                -- the vote reaches this server, which then lets go
                withStoreAt 1 path $ \kels -> do
                    let (p, c) = signed 1 alice (Propose (MoveTo there testKey)) world
                        w = ok (does 1 alice (Propose (MoveTo there testKey)) world)
                        (a, _) = signed 1 alice (Approve (opened w)) w
                    void (admitAction kels p) >> void (admitAction kels a)
                    chSn c `shouldBe` chSn (people w Map.! alice)
                withStore path $ \kels ->
                    void <$> submitMemberEvent kels turned
                        `shouldReturn` Left (GroupMovedAway there)
                (/= rows) <$> withConnection path dumpTables
                    `shouldReturn` True

        it "stores nothing of a refused copy" $ do
            one <- cast
            other <- cast
            let gone = alone 1 (alice one) (MoveTo there testKey) (world one)
            withDb $ \path -> withStore path $ \kels -> do
                replay kels (world other)
                rows <- withConnection path dumpTables
                was <- hostedWhole kels
                r <- startFrom kels Nothing Continue (copied gone)
                r `shouldBe` Left (CopyRefused (NotMovedHere (Just there)))
                withConnection path dumpTables `shouldReturn` rows
                hostedWhole kels `shouldReturn` was

        it "stores all of a copy or nothing" $ do
            one <- cast
            let gone = alone 1 (alice one) (MoveTo there testKey) (world one)
            withDb $ \path -> withStore path $ \kels -> do
                -- Alice's inception goes in, and later a row is refused
                withConnection path $ \c ->
                    execute_
                        c
                        "CREATE TRIGGER injected BEFORE INSERT ON group_since \
                        \BEGIN SELECT RAISE(ABORT, 'injected'); END"
                rows <- withConnection path dumpTables
                r <- try (startFrom kels (Just there) Continue (copied gone))
                either (const True :: SomeException -> Bool) (const False) r
                    `shouldBe` True
                withConnection path dumpTables `shouldReturn` rows
                Map.size . hostedKels <$> hostedWhole kels `shouldReturn` 0
                withConnection path (`execute_` "DROP TRIGGER injected")
                startFrom kels (Just there) Continue (copied gone)
                    >>= (`shouldSatisfy` either (const False) (const True))

    describe "over HTTP" $ do
        it "goes from one server to the other in the hands of a member" $
            twoServers $ \old new Cast{..} w -> do
                let g = theGroup w
                    path = "/groups/" <> T.unpack g
                    b = people w Map.! bob
                    field k = \case
                        (200, Object o) -> KM.lookup k o
                        _ -> Nothing
                closed <- getSigned old b path
                field "movedTo" closed `shouldBe` Just (String (hostName new))
                (status', copy) <- getSigned old b (path <> "/copy")
                status' `shouldBe` 200
                decodeCopy copy `shouldBe` Right (copied w)
                let (late, _) = signed testTime bob (App "x") w
                    act srv e =
                        request srv "POST" "/actions" . Just $
                            encodingToLazyByteString (encodeSignedEvent e)
                act old late
                    >>= (`shouldBe` refusal 410 "movedAway" (hostName new)) . fmap withoutSaid
                request new "POST" "/groups" (Just (encode copy))
                    `shouldReturn` (200, object ["group" .= g])
                opened' <- getSigned new b path
                field "movedTo" opened' `shouldBe` Just Null
                field "head" opened' `shouldBe` field "head" closed
                fst <$> act new late `shouldReturn` 200
                request new "POST" "/groups" (Just (encode copy))
                    `shouldReturn` refusal
                        409
                        "stillServed"
                        "the group is served here"

        it "gives the copy to members only" $
            twoServers $ \old _ _ w -> do
                stranger <- generate $ startChain <$> genKeySet <*> genKeySet
                forM_ (chEvents stranger) $ \e ->
                    request old "POST" "/kel" . Just $
                        encodingToLazyByteString (encodeSignedEvent e)
                let ask g = getSigned old stranger ("/groups/" <> T.unpack g <> "/copy")
                fst <$> ask (theGroup w) `shouldReturn` 403
                there' <- ask (theGroup w)
                ask "Enot-a-group" `shouldReturn` there'
                fst
                    <$> request
                        old
                        "GET"
                        ("/groups/" <> T.unpack (theGroup w) <> "/copy")
                        Nothing
                    `shouldReturn` 401

        it "serves nothing the admins did not send there" $
            twoServers $ \old new Cast{..} w -> do
                let start srv headers =
                        requestWith srv headers "POST" "/groups"
                            . Just
                            . encodingToLazyByteString
                            . encodeCopy
                let waiting srv =
                        ( 202
                        , object
                            ["group" .= theGroup w, "waits" .= hostName srv]
                        )
                start new [] (copied world) `shouldReturn` waiting new
                start old [] (copied w) `shouldReturn` waiting old
                fst <$> start new [("Host", "evil.example")] (copied w)
                    `shouldReturn` 421
                fst <$> request new "POST" "/groups" (Just "{}")
                    `shouldReturn` 400
                start new [] (copied w)
                    `shouldReturn` (200, object ["group" .= theGroup w])

    describe "an address" $ do
        it "has one spelling" $ do
            forM_ ["a.example", "localhost:8080", "10.0.0.1:3000", "x-1.org"] $ \t ->
                addressText <$> address t `shouldBe` Right t
            forM_
                [ ""
                , "https://a.example"
                , "a.example/"
                , "A.example"
                , "a..example"
                , "a.example."
                , "a.example:443"
                , "a.example:80"
                , "a.example:0"
                , "a.example:08"
                , "a.example:65536"
                , "a.example:"
                , "-a.example"
                , "a b"
                ]
                $ \t -> address t `shouldSatisfy` isLeft
  where
    eventsBy who = \case
        e : _ -> eventDigest (event e) == who
        [] -> False

refusal :: Int -> Text -> Text -> (Int, Value)
refusal code name detail =
    (code, object ["error" .= name, "detail" .= detail])

{- | A server whose group has just moved to the second one, which knows
nothing of it yet.
-}
twoServers :: (Srv -> Srv -> Cast -> World -> IO a) -> IO a
twoServers run = withServer $ \old -> withServer $ \new -> do
    people <- castAt testTime
    let (w, hosted, actions) = movedTo (at (hostName new)) testTime people
        send path e = do
            r <-
                request old "POST" path . Just $
                    encodingToLazyByteString (encodeSignedEvent e)
            fst r `shouldBe` 200
    mapM_ (send "/kel") hosted
    mapM_ (send "/actions") actions
    run old new people w

withStore :: FilePath -> (MemberKels () -> IO a) -> IO a
withStore = withStoreAt 9000

withStoreAt :: Integer -> FilePath -> (MemberKels () -> IO a) -> IO a
withStoreAt now path k = do
    kels <- openTestKels noApp (pure now) path
    r <- k kels
    closeTestKels kels
    pure r

-- | Put a world on a stored server, as a recovery.
replay :: MemberKels () -> World -> IO ()
replay kels w =
    startFrom kels Nothing Recover (copied w)
        >>= either (expectationFailure . show) (const (pure ()))
