{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE RecordWildCards #-}

{- |
Module      : LeaveSpec
Description : A group leaves a server that does not help
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The histories of the model's @FlyExample@ with real keys and signatures: a
copy given to another server waits there until more than half of all the
admins have said that the group comes. Then the same on a stored server
and over HTTP.
-}
module LeaveSpec (spec) where

import Control.Monad (forM_, void)
import Data.Aeson (Value (..), object, toJSON, (.=))
import Data.Aeson.Encoding (encodingToLazyByteString)
import Data.Aeson.KeyMap qualified as KM
import Data.Either (isRight)
import Data.Foldable (toList)
import Data.List (sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromJust, isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import GroupFixtures
    ( actWith
    , closeTestKels
    , openTestKels
    , otherKey
    , testKey
    , testSigner
    , testTime
    )
import KelGroups.Address (Address, address)
import KelGroups.App (Change (..), Happening (..), noApp)
import KelGroups.Copy
    ( Copy (..)
    , How (..)
    , StartRefusal (..)
    , Started (..)
    , copyOf
    , encodeCopy
    , startGroup
    )
import KelGroups.GoingBack (Known (..), arrival, arrivals, asks)
import KelGroups.Group
    ( Admitted (..)
    , Coming (..)
    , Config (..)
    , Group (..)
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
    , movedAway
    , noLocking
    , presentAdmins
    , whereItWent
    )
import KelGroups.Group qualified as Group
import KelGroups.Kel (replayKel, rotate)
import KelGroups.Kel.Codec (encodeSignedEvent)
import KelGroups.Kel.Store
    ( MemberKels
    , Opening (GoingOn)
    , StoreRefusal (..)
    , Waiting (..)
    , admitAction
    , hostedWhole
    , openMemberKelsWith
    , publicWaiting
    , startFrom
    , submitMemberEvent
    )
import KelGroups.ServerKey (ServerKey, serverKeyText)
import Keri.Kel (SignedEvent (..))
import MemberKelFixtures
    ( Chain (..)
    , genKeySet
    , rotateChain
    , startChain
    , startIn
    )
import MemberKelStoreSpec (withDb)
import ServerFixtures
    ( getSigned
    , hostName
    , request
    , withServer
    , withoutSaid
    )
import Test.Hspec
    ( Spec
    , describe
    , it
    , shouldBe
    , shouldNotBe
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

-- | What a server holds with its key, and everybody's keys.
data World = World
    { key :: ServerKey
    , server :: Hosted
    , people :: Map Text Chain
    }

-- | Five identities, the first of whom founded the group at 0, alone.
data Cast = Cast
    { alice :: Text
    , bob :: Text
    , elena :: Text
    , franco :: Text
    , gina :: Text
    , born :: Integer
    -- ^ When the group was founded and its admins made
    , founded :: World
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

castAt :: Integer -> IO Cast
castAt t = generate $ do
    a <- startChain <$> genKeySet <*> genKeySet
    let joiner = startIn (chPrefix a) <$> genKeySet <*> genKeySet
    b <- joiner
    e <- joiner
    f <- joiner
    g <- joiner
    let everybody = [a, b, e, f, g]
        start =
            World
                { key = testKey
                , server = foldr hosting none everybody
                , people = Map.fromList [(chPrefix c, c) | c <- everybody]
                }
    pure
        Cast
            { alice = chPrefix a
            , bob = chPrefix b
            , elena = chPrefix e
            , franco = chPrefix f
            , gina = chPrefix g
            , born = t
            , founded = does t (chPrefix a) (Genesis settings testKey) start
            }

ok :: (Show e) => Either e a -> a
ok = either (error . ("setup refused: " <>) . show) id

theGroup :: World -> Text
theGroup = fst . fromJust . Map.lookupMin . hostedChains . server

group :: World -> Group
group w = chainGroup (hostedChains (server w) Map.! theGroup w)

-- | What a member signs on what the server has.
signed :: Integer -> Text -> Payload -> World -> (SignedEvent, Chain)
signed t who pl World{server, people} =
    actWith [actionAnchor t place pl noLocking] (people Map.! who)
  where
    place = case (pl, Map.lookupMin (hostedChains server)) of
        (Genesis{}, _) -> Nothing
        (_, Just (g, chain)) -> Just (g, Group.head chain)
        _ -> Nothing

tries
    :: Integer -> Text -> Payload -> World -> Either GroupRefusal World
tries t who pl w = do
    let (se, c) = signed t who pl w
    Admitted{admittedState} <- admit (key w) t (server w) se
    pure w{server = admittedState, people = Map.insert who c (people w)}

does :: Integer -> Text -> Payload -> World -> World
does t who pl = ok . tries t who pl

-- | Only what the server answers.
answer
    :: Integer -> Text -> Payload -> World -> Either GroupRefusal ()
answer t who pl = void . tries t who pl

-- | The id of the last proposal opened.
opened :: World -> Text
opened = proposalId . last . proposals . group

says :: Integer -> Text -> [Text] -> World -> World
says t i who w = foldl (\x y -> does t y (Approve i) x) w who

-- | Add a member and make them an admin, the given admins saying yes.
makes :: Text -> [Text] -> Cast -> World -> World
makes x who Cast{alice, born} w =
    let proposed =
            does born alice (Propose (Grant x)) (does born alice (Add x) w)
    in  says born (opened proposed) who proposed

-- | Alice and Bob are the admins.
two :: Cast -> World
two c = makes (bob c) [alice c] c (founded c)

-- | And Elena.
three :: Cast -> World
three c = makes (elena c) [bob c] c (two c)

-- | And Franco and Gina.
five :: Cast -> World
five c =
    makes (gina c) [bob c, elena c] c $
        makes (franco c) [bob c, elena c] c (three c)

-- | A new server, that holds nothing, with its own key.
fresh :: ServerKey -> World -> World
fresh k w = w{key = k, server = none}

copied :: World -> Copy
copied w = fromJust (copyOf (server w) (theGroup w))

{- | Give the second server a copy of what the first one had: at this time,
reached at this address. The members then sign on what that server has.
-}
gives
    :: Integer
    -> Address
    -> World
    -> World
    -> Either StartRefusal World
gives now here source held = do
    Started{startedHosted} <-
        startGroup
            (key held)
            now
            (Just here)
            Continue
            (server held)
            (copied source)
    pure
        held
            { server = startedHosted
            , -- everybody signs on from the longer of their histories
              people = Map.unionWith longer (people held) (people source)
            }
  where
    longer a b = if chSn a >= chSn b then a else b

-- | A waiting server given a copy of this world at @now@.
waitingWith :: Integer -> World -> World
waitingWith now w = ok (gives now there w (fresh otherKey w))

-- | The admin says the group comes to the second server.
comes :: Integer -> Text -> World -> World
comes t x = does t x (Come there otherKey)

waits :: World -> Maybe Address
waits w = Map.lookup (theGroup w) (hostedWaits (server w))

-- | Whether the server serves the group: it does not wait and it did not move.
serves :: World -> Bool
serves w = waits w == Nothing && movedAway (server w) (theGroup w) == Nothing

admins' :: World -> [Text]
admins' = admins . groupRoster . group

sameSet :: [Text] -> [Text] -> Bool
sameSet a b = sortOn id a == sortOn id b

actions :: World -> [Text]
actions w =
    map Group.actionDigest . chainActions $
        hostedChains (server w) Map.! theGroup w

{- | The five admins vote the group from this server to 'elsewhere': the
history before the vote, the one with the vote pending, and the server
once the group has left it.
-}
voted :: Cast -> (World, World, World)
voted c@Cast{..} =
    let quiet = does 500 bob Present (does 500 alice Present (five c))
        proposed = does 500 alice (Propose (MoveTo elsewhere testKey)) quiet
        approved = says 500 (opened proposed) [bob] proposed
    in  (quiet, approved, does 1200 alice Present approved)

-- | Where the server says the group went.
went :: World -> Maybe Address
went w = whereItWent (server w) (theGroup w)

-- | What a change of key does to what a server holds.
rekey :: Text -> World -> IO World
rekey who w = do
    next <- generate genKeySet
    let (se, c) = rotateChain next (people w Map.! who)
        kel = ok (rotate (hostedKels (server w) Map.! who) se)
    pure
        w
            { server =
                (server w)
                    { hostedKels = Map.insert who kel (hostedKels (server w))
                    }
            , people = Map.insert who c (people w)
            }

asked :: World -> [(Text, Text, Mutation, [Text])]
asked w =
    [ (proposalId q, proposer q, mutation q, approvals q)
    | q <- proposals (group w)
    ]

-- --------------------------------------------------------
-- Checks
-- --------------------------------------------------------

spec :: Spec
spec = describe "Leaving a server that does not help" $ do
    describe "the model's histories" $ do
        it "takes nothing but that the group comes here, until it has" $ do
            c@Cast{..} <- cast
            let waiting = waitingWith 9 (two c)
            waits waiting `shouldBe` Just there
            serves waiting `shouldBe` False
            actions waiting `shouldBe` actions (two c)
            forM_
                [ App "x"
                , Present
                , Come elsewhere otherKey
                , Come there testKey
                ]
                $ \pl -> answer 9 alice pl waiting `shouldBe` Left (WaitingFor there)
            answer 9 alice (Come there otherKey) waiting `shouldBe` Right ()

        it "needs more than half of all the admins: one of two is not enough" $ do
            c@Cast{..} <- cast
            let one = comes 9 alice (waitingWith 9 (two c))
            serves one `shouldBe` False
            coming (group one) `shouldBe` [Coming alice there otherKey]
            answer 9 alice (Come there otherKey) one `shouldBe` Left AlreadySaid
            let flown = comes 9 bob one
            serves flown `shouldBe` True
            place (group flown) `shouldBe` Just there
            acceptedKey (group flown) `shouldBe` otherKey
            coming (group flown) `shouldBe` []
            answer 9 bob (App "x") flown `shouldBe` Right ()

        it "takes the word of admins only" $ do
            Cast{..} <- cast
            let w = waitingWith 9 (does 0 alice (Add bob) founded)
            answer 9 bob (Come there otherKey) w `shouldBe` Left NotAnAdmin

        it "lets a member change key first and then say it" $ do
            c@Cast{..} <- cast
            w <- rekey bob (waitingWith 9 (two c))
            serves (comes 9 bob (comes 9 alice w)) `shouldBe` True

        it "moves with a change passed by those present, that shares no admin" $ do
            c@Cast{..} <- cast
            let quiet =
                    does 500 bob Present (does 500 alice Present (five c))
                proposed =
                    does 500 alice (Propose (MoveTo elsewhere testKey)) quiet
                approved = says 500 (opened proposed) [bob] proposed
                gone = does 1200 alice Present approved
            place (group gone) `shouldBe` Just elsewhere
            let other =
                    foldl
                        (flip (comes 1200))
                        (waitingWith 1200 quiet)
                        [elena, franco, gina]
            serves other `shouldBe` True
            place (group other) `shouldBe` Just there

        it "lets admins removed while silent take the group from an old copy" $ do
            c@Cast{..} <- cast
            let alone = does 500 alice Present (three c)
                removes t x w =
                    let proposed = does t alice (Propose (Revoke x)) w
                        approved = says t (opened proposed) [alice] proposed
                    in  does (t + 700) alice Present approved
                removed = removes 1200 elena (removes 500 bob alone)
            admins' removed `shouldBe` [alice]
            let back =
                    comes 2000 elena (comes 2000 bob (waitingWith 2000 (three c)))
            serves back `shouldBe` True
            admins' back `shouldSatisfy` sameSet [alice, bob, elena]
            actions back `shouldNotBe` actions removed
            take 7 (actions back) `shouldBe` take 7 (actions removed)

        it "hears everybody on arrival and lets no open question fall due" $ do
            c@Cast{..} <- cast
            let alone = does 500 alice Present (three c)
                proposed = does 500 alice (Propose (Revoke bob)) alone
                pending = says 500 (opened proposed) [alice] proposed
                late = waitingWith 5000 pending
            map (isJust . due) (proposals (group pending)) `shouldBe` [True]
            presentAdmins (group pending) `shouldBe` [alice]
            let one = comes 5000 bob late
            serves one `shouldBe` False
            presentAdmins (group one) `shouldBe` [alice]
            let landed = comes 5000 elena one
            serves landed `shouldBe` True
            presentAdmins (group landed)
                `shouldSatisfy` sameSet [alice, bob, elena]
            admins' landed `shouldSatisfy` sameSet [alice, bob, elena]
            map due (proposals (group landed)) `shouldBe` [Nothing]
            asked landed `shouldBe` asked pending

        it "tells the application who is back and that the group is elsewhere" $ do
            c@Cast{..} <- cast
            let alone = does 500 alice Present (three c)
                one = comes 5000 bob (waitingWith 5000 alone)
                changes pl w =
                    let (se, _) = signed 5000 elena pl w
                        Admitted{admittedStep} =
                            ok (admit (key w) 5000 (server w) se)
                    in  ( map change (Group.passed admittedStep)
                        , map change (Group.caused admittedStep)
                        )
                told x w =
                    let (se, _) = signed 5000 x (Come there otherKey) w
                        Admitted{admittedStep} =
                            ok (admit (key w) 5000 (server w) se)
                    in  Group.passed admittedStep <> Group.caused admittedStep
            length (told bob (waitingWith 5000 alone)) `shouldBe` 0
            changes (Come there otherKey) one
                `shouldBe` ([CameBack elena, CameBack bob], [Configured])

        it "drops the open questions about where the group is" $ do
            c@Cast{..} <- cast
            let quiet =
                    does 500 bob Present (does 500 alice Present (five c))
                proposed =
                    does 500 alice (Propose (MoveTo elsewhere testKey)) quiet
                approved = says 500 (opened proposed) [bob] proposed
                over =
                    foldl
                        (flip (comes 600))
                        (waitingWith 600 approved)
                        [elena, franco, gina]
            length (proposals (group approved)) `shouldBe` 1
            serves over `shouldBe` True
            proposals (group over) `shouldBe` []

        it "drops an election, since an admin is present again" $ do
            Cast{..} <- cast
            let w = does 500 bob Present (does 0 alice (Add bob) founded)
                electing = does 500 bob (Propose (Elect bob)) w
                over = comes 900 alice (waitingWith 900 electing)
            map mutation (proposals (group electing)) `shouldBe` [Elect bob]
            serves over `shouldBe` True
            proposals (group over) `shouldBe` []

        it "takes no coming where the group is served" $ do
            c@Cast{..} <- cast
            answer 9 alice (Come elsewhere testKey) (two c)
                `shouldBe` Left ServedHere

        it "waits with a history that puts the group here under another key" $ do
            c@Cast{..} <- cast
            let flown = comes 9 bob (comes 9 alice (waitingWith 9 (two c)))
                again = ok (gives 9 there flown (fresh testKey flown))
            waits again `shouldBe` Just there

        it "counts for one server nothing said of another" $ do
            c@Cast{..} <- cast
            let one = comes 9 alice (waitingWith 9 (two c))
                other = ok (gives 9 there one (fresh testKey one))
                told x = does 9 x (Come there testKey)
            waits other `shouldBe` Just there
            serves (told bob other) `shouldBe` False
            serves (told alice (told bob other)) `shouldBe` True

    describe "going back, as the model's @GoingBackExample@" $ do
        let chainOf w = hostedChains (server w) Map.! theGroup w
            knows w =
                Known
                    (admins' w)
                    (map (arrival) (arrivals (chainOf w)))
            wouldAsk who k =
                fmap (arrival) . asks who k . arrivals . chainOf
            -- another history from the same place, with keys of its own
            whole c@Cast{..} = does 1 bob Present (does 0 alice (Add franco) (three c))
            late c@Cast{..} = does 2 elena (App "8") (does 2 alice (App "7") (whole c))
            forked c@Cast{..} = does 3 bob (App "9") (whole c)
        it
            "asks once more than half of the admins that were known stand by it"
            $ do
                c@Cast{..} <- cast
                let known = knows (late c)
                    chosen = waitingWith 9 (forked c)
                    first' = comes 9 alice chosen
                    second = comes 9 bob first'
                    after = does 9 alice (App "10") second
                wouldAsk franco known (forked c) `shouldBe` Nothing
                wouldAsk franco known chosen `shouldBe` Nothing
                wouldAsk franco known first' `shouldBe` Nothing
                wouldAsk franco known second `shouldSatisfy` isJust
                -- the same arrival, whatever was signed since
                wouldAsk franco known after `shouldBe` wouldAsk franco known second
                -- who had seen it is not taken back by it
                knownArrivals (knows after)
                    `shouldBe` toList (wouldAsk franco known second)
                wouldAsk franco (knows after) second `shouldBe` Nothing
                wouldAsk elena (knows (late c)) second
                    `shouldBe` wouldAsk franco known second

        it "does not go where one admin alone has put the others out" $ do
            c@Cast{..} <- cast
            let known = knows (does 1 elena (App "7") (three c))
                still = does 500 alice Present (three c)
                removes t x w =
                    let w' = does t alice (Propose (Revoke x)) w
                        w'' = does t alice (Approve (opened w')) w'
                    in  does (t + 700) alice Present w''
                removed = removes 1200 elena (removes 500 bob still)
                made = comes 2000 alice (waitingWith 2000 removed)
            admins' made `shouldBe` [alice]
            serves made `shouldBe` True
            -- the group arrived, for that history
            length (arrivals (chainOf made)) `shouldBe` 1
            wouldAsk franco known made `shouldBe` Nothing
            wouldAsk franco known (does 2001 alice (App "11") made)
                `shouldBe` Nothing

    describe "a longer copy" $ do
        let threeAndAlone c@Cast{..} =
                let alone = does 500 alice Present (three c)
                    removes t x w =
                        let proposed = does t alice (Propose (Revoke x)) w
                            approved = says t (opened proposed) [alice] proposed
                        in  does (t + 700) alice Present approved
                in  (three c, removes 1200 elena (removes 500 bob alone))

        it "ends as if it had been given first, while nobody has said it" $ do
            c@Cast{..} <- cast
            let (old, new) = threeAndAlone c
                early = waitingWith 2000 old
                updated = ok (gives 2000 there new early)
            admins' early `shouldSatisfy` sameSet [alice, bob, elena]
            admins' updated `shouldBe` [alice]
            actions updated `shouldBe` actions (waitingWith 2000 new)
            answer 2000 bob (Come there otherKey) updated
                `shouldBe` Left NotAnAdmin
            serves (comes 2000 alice updated) `shouldBe` True

        it "is refused once an admin has said it, and so is any other copy" $ do
            c@Cast{..} <- cast
            let (old, new) = threeAndAlone c
                early = waitingWith 2000 old
                signed' = comes 2000 bob early
            void (gives 2000 there new signed') `shouldBe` Left SignedToComeHere
            void (gives 2000 there old signed') `shouldBe` Left SignedToComeHere
            void (gives 2000 elsewhere old signed')
                `shouldBe` Left SignedToComeHere
            (waits <$> gives 2000 elsewhere old early)
                `shouldBe` Right (Just elsewhere)

        it "keeps a change of key made at the waiting server" $ do
            c@Cast{..} <- cast
            let (old, new) = threeAndAlone c
            rekeyed <- rekey bob (waitingWith 2000 old)
            let updated = ok (gives 2000 there new rekeyed)
            Map.lookup bob (hostedKels (server updated))
                `shouldBe` Map.lookup bob (hostedKels (server rekeyed))
            admins' updated `shouldBe` [alice]

        it "is refused when that member signed with the old key meanwhile" $ do
            c@Cast{..} <- cast
            let busy = does 9 bob (App "x") (two c)
            rekeyed <- rekey bob (waitingWith 9 (two c))
            void (gives 9 there busy (fresh otherKey busy))
                `shouldBe` Right ()
            void (gives 9 there busy (waitingWith 9 (two c)))
                `shouldBe` Right ()
            void (gives 9 there busy rekeyed)
                `shouldBe` Left (Diverges bob)

    describe "a server that the group left" $ do
        it
            "takes no copy that lacks what it has recorded, and says where it went"
            $ do
                c <- cast
                let (quiet, approved, gone) = voted c
                movedAway (server gone) (theGroup gone) `shouldBe` Just elsewhere
                went gone `shouldBe` Just elsewhere
                forM_ [quiet, approved] $ \old ->
                    void (gives 2000 there old gone) `shouldBe` Left LacksRecorded

        it
            "takes all it has recorded, waits, and says both until the group is back"
            $ do
                c@Cast{..} <- cast
                let (quiet, _, gone) = voted c
                    back = ok (gives 2000 there gone gone)
                waits back `shouldBe` Just there
                went back `shouldBe` Just elsewhere
                void (gives 2000 there quiet back) `shouldBe` Left LacksRecorded
                -- this server signs with its first key
                let comesBack x = does 2000 x (Come there testKey)
                    two' = comesBack franco (comesBack elena back)
                went two' `shouldBe` Just elsewhere
                let returned = comesBack gina two'
                serves returned `shouldBe` True
                went returned `shouldBe` Nothing

        it "is not stopped by an identity a stranger hosted for the group" $ do
            c@Cast{..} <- cast
            stranger <-
                generate $ startIn (theGroup founded) <$> genKeySet <*> genKeySet
            let (_, _, gone) = voted c
                crowded = gone{server = hosting stranger (server gone)}
            (waits <$> gives 2000 there gone crowded)
                `shouldBe` Right (Just there)

        it "takes the group back, whatever keys were changed here meanwhile" $ do
            c@Cast{..} <- cast
            let (quiet, _, gone) = voted c
            -- elena will be removed there, gina signs nothing there
            rekeyed <-
                rekey elena =<< rekey gina (ok (gives 2000 there gone gone))
            let atOther =
                    ok (gives 2000 elsewhere gone (fresh testKey gone))
                removing = does 2000 alice (Propose (Revoke elena)) atOther
                approved = says 2000 (opened removing) [bob] removing
                removed = does 2700 alice Present approved
                returning =
                    does 2700 alice (Propose (MoveTo there testKey)) removed
                agreed = says 2700 (opened returning) [bob] returning
                back = does 3400 alice Present agreed
                taken = ok (gives 3400 there back rekeyed)
            serves taken `shouldBe` True
            went taken `shouldBe` Nothing
            (elena `elem` admins' taken) `shouldBe` False
            forM_ [elena, gina] $ \who ->
                Map.lookup who (hostedKels (server taken))
                    `shouldBe` Map.lookup who (hostedKels (server rekeyed))
            void (gives 3400 there quiet rekeyed) `shouldBe` Left LacksRecorded

        it "says nothing of the kind where it never had the group" $ do
            c <- cast
            let (_, _, gone) = voted c
                new = waitingWith 2000 gone
            waits new `shouldBe` Just there
            went new `shouldBe` Nothing

    describe "a copy that parts from the one waiting" $
        it "is said to part, not to be broken" $ do
            c@Cast{..} <- cast
            let w = two c
                one = does 9 bob (App "x") w
                other = does 9 alice (App "y") w
            (void . gives 9 there other =<< gives 9 there one (fresh otherKey w))
                `shouldBe` Left (Diverges bob)

    describe "a stored server" $ do
        it "knows after a restart that the group had left it" $ do
            c@Cast{..} <- cast
            let w = two c
                held = ok (gives testTime there w (fresh testKey w))
                come = Come there testKey
                one = does testTime alice come held
                served = does testTime bob come one
                proposed =
                    does testTime alice (Propose (MoveTo elsewhere testKey)) served
                gone = does testTime bob (Approve (opened proposed)) proposed
                start kels of' =
                    startFrom kels (Just there) Continue (copied of')
                signedBy who pl = fst . signed testTime who pl
            went gone `shouldBe` Just elsewhere
            withDb $ \path -> do
                withStore path $ \kels -> do
                    start kels w >>= (`shouldSatisfy` isRight)
                    forM_
                        [ signedBy alice come held
                        , signedBy bob come one
                        , signedBy alice (Propose (MoveTo elsewhere testKey)) served
                        , signedBy bob (Approve (opened proposed)) proposed
                        ]
                        $ \se -> admitAction kels se >>= (`shouldSatisfy` isRight)
                withStore path $ \kels -> do
                    start kels w
                        `shouldReturn` Left (CopyRefused LacksRecorded)
                    start kels gone >>= (`shouldSatisfy` isRight)
                back <- withStore path hostedWhole
                whereItWent back (theGroup w) `shouldBe` Just elsewhere
                Map.elems (hostedWaits back) `shouldBe` [there]
                withStore path $ \kels -> do
                    hostedWhole kels `shouldReturn` back
                    start kels w
                        `shouldReturn` Left (CopyRefused LacksRecorded)

        it "takes the group back after a restart, with a key changed here" $ do
            c@Cast{..} <- cast
            next <- generate genKeySet
            -- elena is a member and no admin
            let w = does born alice (Add elena) (two c)
                held = ok (gives testTime there w (fresh testKey w))
                come = Come there testKey
                one = does testTime alice come held
                served = does testTime bob come one
                proposed =
                    does testTime alice (Propose (MoveTo elsewhere testKey)) served
                gone = does testTime bob (Approve (opened proposed)) proposed
                atOther =
                    ok (gives testTime elsewhere gone (fresh testKey gone))
                returning =
                    does testTime alice (Propose (MoveTo there testKey)) atOther
                back =
                    does testTime bob (Approve (opened returning)) returning
                (turned, _) = rotateChain next (people w Map.! elena)
                start kels of' =
                    startFrom kels (Just there) Continue (copied of')
                signedBy who pl = fst . signed testTime who pl
            went gone `shouldBe` Just elsewhere
            withDb $ \path -> do
                withStore path $ \kels -> do
                    start kels w >>= (`shouldSatisfy` isRight)
                    forM_
                        [ signedBy alice come held
                        , signedBy bob come one
                        , signedBy alice (Propose (MoveTo elsewhere testKey)) served
                        , signedBy bob (Approve (opened proposed)) proposed
                        ]
                        $ \se -> admitAction kels se >>= (`shouldSatisfy` isRight)
                    start kels gone >>= (`shouldSatisfy` isRight)
                    submitMemberEvent kels turned
                        >>= (`shouldSatisfy` isRight)
                before <- withStore path hostedWhole
                withStore path $ \kels -> do
                    start kels back >>= (`shouldSatisfy` isRight)
                    after <- hostedWhole kels
                    hostedWaits after `shouldBe` Map.empty
                    whereItWent after (theGroup w) `shouldBe` Nothing
                    Map.lookup elena (hostedKels after)
                        `shouldBe` Map.lookup elena (hostedKels before)
                withStore path $ \kels -> do
                    hostedWaits <$> hostedWhole kels `shouldReturn` Map.empty
                    start kels w `shouldReturn` Left (CopyRefused StillServed)

        it "counts nobody as removed by the clock while it waits" $ do
            c@Cast{..} <- cast
            let alone = does 500 alice Present (three c)
                proposed = does 500 alice (Propose (Remove elena)) alone
                -- due at 1200, and the server's clock is long past it
                pending = says 500 (opened proposed) [alice] proposed
            map (isJust . due) (proposals (group pending)) `shouldBe` [True]
            chains <- generate ((,,) <$> genKeySet <*> genKeySet <*> genKeySet)
            let (k1, k2, k3) = chains
                (first, c1) = rotateChain k1 (people pending Map.! elena)
                (second, c2) = rotateChain k2 c1
                (third, _) = rotateChain k3 c2
            withDb $ \path -> do
                kels <-
                    openMemberKelsWith
                        (pure testSigner)
                        publicWaiting{waitingAfterRemoval = 1}
                        (GoingOn "test")
                        noApp
                        (pure 5000)
                        path
                startFrom kels (Just there) Continue (copied pending)
                    >>= (`shouldSatisfy` isRight)
                forM_ [first, second, third] $ \se ->
                    submitMemberEvent kels se >>= (`shouldSatisfy` isRight)
                closeTestKels kels

        it "keeps what it was told over a restart, and serves after" $ do
            c@Cast{..} <- cast
            let w = two c
                held = ok (gives testTime there w (fresh testKey w))
                come = Come there testKey
                one = does testTime alice come held
                signedBy who = fst . signed testTime who come
                start kels =
                    startFrom kels (Just there) Continue (copied w)
            withDb $ \path -> do
                withStore path $ \kels -> do
                    start kels >>= (`shouldSatisfy` isRight)
                    admitAction kels (signedBy alice held)
                        >>= (`shouldSatisfy` isRight)
                before <- withStore path hostedWhole
                Map.elems (hostedWaits before) `shouldBe` [there]
                withStore path $ \kels -> do
                    hostedWhole kels `shouldReturn` before
                    fmap void (admitAction kels (signedBy alice one))
                        `shouldReturn` Left AlreadySaid
                    start kels
                        `shouldReturn` Left (CopyRefused SignedToComeHere)
                    admitAction kels (signedBy bob one)
                        >>= (`shouldSatisfy` isRight)
                served <- withStore path hostedWhole
                hostedWaits served `shouldBe` Map.empty
                Map.elems (hostedSince served) `shouldBe` [there]
                withStore path $ \kels ->
                    hostedWhole kels `shouldReturn` served

        it "keeps a change of key made while it waits" $ do
            c@Cast{..} <- cast
            next <- generate genKeySet
            let w = two c
                (turned, _) = rotateChain next (people w Map.! bob)
                start kels =
                    startFrom kels (Just there) Continue (copied w)
            withDb $ \path -> do
                withStore path $ \kels -> do
                    start kels >>= (`shouldSatisfy` isRight)
                    submitMemberEvent kels turned
                        >>= (`shouldSatisfy` isRight)
                before <- withStore path hostedWhole
                withStore path $ \kels -> do
                    start kels >>= (`shouldSatisfy` isRight)
                    hostedWhole kels `shouldReturn` before

        it "starts as before for whoever runs it, waiting or not" $ do
            c <- cast
            let w = two c
            withDb $ \path -> do
                withStore path $ \kels -> do
                    startFrom kels (Just there) Continue (copied w)
                        >>= (`shouldSatisfy` isRight)
                    startFrom kels Nothing Recover (copied w)
                        >>= (`shouldSatisfy` isRight)
                    hostedWaits <$> hostedWhole kels `shouldReturn` Map.empty
                withStore path $ \kels ->
                    hostedWaits <$> hostedWhole kels `shouldReturn` Map.empty

    describe "over HTTP" $ do
        it "says diverges for a true copy that parts from the one waiting" $
            withServer $ \new -> do
                c@Cast{..} <- castAt testTime
                let w = two c
                    one = does testTime bob (App "x") w
                    other = does testTime alice (App "y") w
                    post of' =
                        request new "POST" "/groups" . Just $
                            encodingToLazyByteString (encodeCopy (copied of'))
                fst <$> post one `shouldReturn` 202
                post other `shouldReturn` refusal 409 "diverges" bob

        it "says both that it waits and where the group went" $
            withServer $ \new -> do
                c@Cast{..} <- castAt testTime
                let w = two c
                    g = theGroup w
                    path = "/groups/" <> T.unpack g
                    here = at (hostName new)
                    held = ok (gives testTime here w (fresh testKey w))
                    come = Come here testKey
                    one = does testTime alice come held
                    served = does testTime bob come one
                    proposed =
                        does testTime alice (Propose (MoveTo elsewhere testKey)) served
                    gone =
                        does testTime bob (Approve (opened proposed)) proposed
                    post of' =
                        request new "POST" "/groups" . Just $
                            encodingToLazyByteString (encodeCopy (copied of'))
                    act who pl on =
                        fmap fst
                            . request new "POST" "/actions"
                            . Just
                            . encodingToLazyByteString
                            . encodeSignedEvent
                            . fst
                            $ signed testTime who pl on
                    field k = \case
                        (200, Object o) -> KM.lookup k o
                        _ -> Nothing
                    reader on = getSigned new (people on Map.! bob) path
                    elsewhere' = Just (String "elsewhere.example:8443")
                fst <$> post w `shouldReturn` 202
                mapM
                    (\(who, pl, on) -> act who pl on)
                    [ (alice, come, held)
                    , (bob, come, one)
                    , (alice, Propose (MoveTo elsewhere testKey), served)
                    , (bob, Approve (opened proposed), proposed)
                    ]
                    `shouldReturn` [200, 200, 200, 200]
                post w
                    `shouldReturn` refusal
                        409
                        "lacksRecorded"
                        "this copy lacks actions this server has recorded of the group"
                post gone
                    `shouldReturn` ( 202
                                   , object ["group" .= g, "waits" .= hostName new]
                                   )
                told <- reader gone
                field "waits" told `shouldBe` Just (String (hostName new))
                field "movedTo" told `shouldBe` elsewhere'

        it "waits for the admins, says so, and serves when they have said it" $
            withServer $ \new -> do
                c@Cast{..} <- castAt testTime
                let w = two c
                    g = theGroup w
                    path = "/groups/" <> T.unpack g
                    here = at (hostName new)
                    held = ok (gives testTime here w (fresh testKey w))
                    come = Come here testKey
                    one = does testTime alice come held
                    post body = request new "POST" "/groups" (Just body)
                    field k = \case
                        (200, Object o) -> KM.lookup k o
                        _ -> Nothing
                    act who pl on =
                        fmap (fmap withoutSaid)
                            . request new "POST" "/actions"
                            . Just
                            . encodingToLazyByteString
                            . encodeSignedEvent
                            . fst
                            $ signed testTime who pl on
                    copy = encodingToLazyByteString (encodeCopy (copied w))
                    reader who on =
                        getSigned new (people on Map.! who) path
                post copy
                    `shouldReturn` ( 202
                                   , object ["group" .= g, "waits" .= hostName new]
                                   )
                waiting <- reader bob held
                field "waits" waiting
                    `shouldBe` Just (String (hostName new))
                field "movedTo" waiting `shouldBe` Just Null
                fst <$> getSigned new (people held Map.! bob) (path <> "/copy")
                    `shouldReturn` 200
                act bob (App "x") held
                    `shouldReturn` refusal 409 "waitingForAdmins" (hostName new)
                fst <$> act alice come held `shouldReturn` 200
                post copy
                    `shouldReturn` refusal
                        409
                        "signedToComeHere"
                        "this group already has signatures to come here"
                told <- reader alice one
                field "coming" told
                    `shouldBe` Just
                        ( toJSON
                            [ object
                                [ "admin" .= alice
                                , "to" .= hostName new
                                , "key" .= serverKeyText testKey
                                ]
                            ]
                        )
                fst <$> act alice come one `shouldReturn` 409
                fst <$> act bob come one `shouldReturn` 200
                served <- reader bob held
                field "waits" served `shouldBe` Just Null
                field "coming" served `shouldBe` Just (toJSON ([] :: [Value]))
                field "server" served
                    `shouldBe` Just (String (serverKeyText testKey))

refusal :: Int -> Text -> Text -> (Int, Value)
refusal code name detail =
    (code, object ["error" .= name, "detail" .= detail])

withStore :: FilePath -> (MemberKels () -> IO a) -> IO a
withStore path act = do
    kels <- openTestKels noApp (pure testTime) path
    r <- act kels
    closeTestKels kels
    pure r
