{-# LANGUAGE NamedFieldPuns #-}

{- |
Module      : NeverStallsSpec
Description : The rules of a group that never stalls
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

The scenarios of @lean/KelGroups/Sovereign/Example.lean@, case by
case, against the pure group machine, and properties over generated
histories that mirror the statements about them.
-}
module NeverStallsSpec (spec) where

import Data.Either (isRight)
import Data.Foldable (foldl', forM_)
import Data.List (nub)
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as T
import GroupFixtures (otherKey, testKey)
import KelGroups.Address (Address, address)
import KelGroups.App
    ( AppRefusal (..)
    , AppRules (..)
    , Change (..)
    , Happening (..)
    )
import KelGroups.Group
    ( Config (..)
    , Group (..)
    , GroupRefusal (..)
    , Move (..)
    , Mutation (..)
    , Payload (..)
    , Proposal (..)
    , Roster (..)
    , Stepped (..)
    , ThresholdRule (..)
    , advance
    , awaited
    , decodePayload
    , electorate
    , emptyGroup
    , encodePayload
    , groupOk
    , mayApprove
    , presentAdmins
    , presentMembers
    , thresholdCount
    , thresholdValid
    )
import KelGroups.GroupView (GroupView)
import KelGroups.GroupView qualified as View
import KelGroups.Replay (applyStep)
import Numeric.Natural (Natural)
import Test.Hspec hiding (after, before)
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck

alice, bob, carol, dave, erin, frank, gina, hank :: Text
alice = "alice"
bob = "bob"
carol = "carol"
dave = "dave"
erin = "erin"
frank = "frank"
gina = "gina"
hank = "hank"

cfg :: Integer -> Integer -> Config
cfg s w = Config s w (MoreThan 1 2) 1

-- | Silence 30, wait 7.
month :: Config
month = cfg 30 7

act :: Integer -> Text -> Payload -> Move
act t s = Move "" s t

create :: Integer -> Text -> Config -> Move
create t s c = act t s (Genesis c testKey)

add :: Integer -> Text -> Text -> Move
add t s x = act t s (Add x)

propose :: Integer -> Text -> Text -> Mutation -> Move
propose t s i m = Move i s t (Propose m)

approve :: Integer -> Text -> Text -> Move
approve t s i = act t s (Approve i)

withdraw :: Integer -> Text -> Text -> Move
withdraw t s i = act t s (Withdraw i)

sign, leave :: Integer -> Text -> Move
sign t s = act t s Present
leave t s = act t s Leave

vote :: Integer -> Text -> Move
vote t s = act t s (App "vote")

-- | Offer a move to the group when the server's clock says @now@.
offer
    :: Integer
    -> Integer
    -> Group
    -> Move
    -> Either GroupRefusal Stepped
offer skew now = groupOk skew (const (Right ())) (Just now)

-- | Run moves that must all be admitted, each on time.
run
    :: Integer
    -> Either GroupRefusal Group
    -> [Move]
    -> Either GroupRefusal Group
run skew = foldl' $ \g m ->
    g >>= \g' -> stepGroup <$> offer skew (moveTime m) g' m

founded :: Integer -> [Move] -> Either GroupRefusal Group
founded skew = run skew (Right emptyGroup)

-- | Why a group that exists refuses a move.
refusal
    :: Integer
    -> Either GroupRefusal Group
    -> Move
    -> Maybe GroupRefusal
refusal skew eg m = case eg of
    Left r -> error ("the group was not built: " <> show r)
    Right g ->
        either Just (const Nothing) $ offer skew (moveTime m) g m

passedBy
    :: Integer
    -> Either GroupRefusal Group
    -> Move
    -> Either GroupRefusal [Told]
passedBy skew eg m =
    eg >>= \g ->
        map told . passed <$> offer skew (moveTime m) g m

membersOf
    , adminsOf
    , presentOf
        :: Either GroupRefusal Group -> Either GroupRefusal [Text]
membersOf = fmap (members . groupRoster)
adminsOf = fmap (admins . groupRoster)
presentOf = fmap presentAdmins

dues
    :: Either GroupRefusal Group
    -> Either GroupRefusal [Maybe Integer]
dues = fmap (map due . proposals)

approvalsOf
    :: Either GroupRefusal Group -> Either GroupRefusal [[Text]]
approvalsOf = fmap (map approvals . proposals)

configOf
    :: Either GroupRefusal Group -> Either GroupRefusal Config
configOf = fmap config

-- | Members, admins by status and present admins of a view.
type Seen = ([Text], [Text], [Text])

-- | A happening, with its threshold read at 3 and 5 voters.
type Told = (Change, Seen, Seen, (Natural, Natural))

seenIn :: GroupView -> Seen
seenIn v =
    ( View.members v
    , filter (`View.hasAdmin` v) (View.members v)
    , View.admins v
    )

told :: Happening -> Told
told (Happening change before after threshold) =
    ( change
    , seenIn before
    , seenIn after
    , (threshold 3, threshold 5)
    )

two, three, four, five :: Config -> [Move]
two c =
    [ create 0 alice c
    , add 0 alice bob
    , propose 0 alice "1" (Grant bob)
    , approve 0 alice "1"
    ]
three c =
    two c
        <> [ add 0 alice carol
           , propose 0 alice "2" (Grant carol)
           , approve 0 bob "2"
           ]
four c =
    three c
        <> [ add 0 alice dave
           , propose 0 alice "3" (Grant dave)
           , approve 0 bob "3"
           , approve 0 carol "3"
           ]
five c =
    four c
        <> [ add 0 alice erin
           , propose 0 alice "4" (Grant erin)
           , approve 0 bob "4"
           , approve 0 carol "4"
           ]

spec :: Spec
spec = describe "a group that never stalls" $ do
    scenarios
    concernedSpec
    takeBackSpec
    applicationSpec
    wireSpec
    properties

scenarios :: Spec
scenarios = do
    it "founds five admins" $
        adminsOf (founded 1 (five month))
            `shouldBe` Right [erin, dave, carol, bob, alice]

    describe "the lone admin back from holiday" $ do
        let lone =
                founded
                    1
                    [ create 0 alice month
                    , add 0 alice bob
                    , add 0 alice carol
                    ]
            away =
                run
                    1
                    lone
                    [ propose 95 bob "5" (Elect bob)
                    , approve 95 bob "5"
                    ]
            home = run 1 away [sign 100 alice]
        it "elects nobody while she is present" $
            refusal 1 lone (propose 30 bob "5" (Elect bob))
                `shouldBe` Just AdminPresent
        it "lets an election wait while she is away" $
            dues away `shouldBe` Right [Just 103]
        it "cancels the election when she signs in time" $ do
            dues home `shouldBe` Right []
            adminsOf home `shouldBe` Right [alice]
            membersOf
                ( run
                    1
                    home
                    [ propose 100 alice "6" (Remove bob)
                    , approve 100 alice "6"
                    ]
                )
                `shouldBe` Right [carol, alice]
        it "keeps the decision when she is back too late" $
            adminsOf (run 1 away [sign 104 alice])
                `shouldBe` Right [bob, alice]

    describe "one of two admins dies" $ do
        let pair = founded 1 (two month)
            removing =
                run
                    1
                    pair
                    [ propose 31 alice "5" (Remove bob)
                    , approve 31 alice "5"
                    ]
        it "refuses the proposer while the other is present" $
            refusal
                1
                (run 1 pair [propose 20 alice "5" (Remove bob)])
                (approve 20 alice "5")
                `shouldBe` Just OwnProposal
        it "lets the proposer approve once the other is silent" $
            dues removing `shouldBe` Right [Just 39]
        it "waits, then removes" $ do
            membersOf (run 1 removing [sign 38 alice])
                `shouldBe` Right [bob, alice]
            membersOf (run 1 removing [sign 39 alice])
                `shouldBe` Right [alice]
            adminsOf (run 1 removing [sign 39 alice])
                `shouldBe` Right [alice]

    describe "a waiting removal cancelled by a signature" $ do
        let contested =
                run
                    1
                    (founded 1 (two month))
                    [ propose 40 alice "5" (Remove bob)
                    , approve 40 alice "5"
                    ]
        it "is cancelled by the target signing in time" $ do
            dues contested `shouldBe` Right [Just 48]
            dues (run 1 contested [sign 43 bob])
                `shouldBe` Right [Nothing]
            membersOf
                (run 1 contested [sign 43 bob, sign 60 alice])
                `shouldBe` Right [bob, alice]
        it "refuses the target after the deadline" $ do
            refusal 1 contested (sign 48 bob)
                `shouldBe` Just NotAMember
            membersOf (run 1 contested [sign 49 alice])
                `shouldBe` Right [alice]

    describe "dead admins among three and four" $ do
        it "removes one of three on the other's approval" $ do
            let g =
                    run
                        1
                        (founded 1 (three month))
                        [ propose 31 alice "5" (Remove carol)
                        , approve 32 bob "5"
                        ]
            dues g `shouldBe` Right []
            adminsOf g `shouldBe` Right [bob, alice]
        it "takes effect at once with a majority of all" $ do
            let g =
                    run
                        1
                        (founded 1 (four month))
                        [ sign 31 carol
                        , propose 31 alice "5" (Remove dave)
                        , approve 31 bob "5"
                        ]
            dues g `shouldBe` Right [Nothing]
            adminsOf (run 1 g [approve 32 carol "5"])
                `shouldBe` Right [carol, bob, alice]

    describe "the only admin dies" $ do
        let lone =
                founded
                    1
                    [ create 0 alice month
                    , add 0 alice bob
                    , add 0 alice carol
                    ]
            vacant =
                run
                    1
                    lone
                    [ propose 31 bob "5" (Elect bob)
                    , approve 32 carol "5"
                    ]
            elected = run 1 vacant [sign 40 bob]
        it "members elect one of them after the wait" $ do
            dues vacant `shouldBe` Right [Just 40]
            presentOf vacant `shouldBe` Right []
            adminsOf elected `shouldBe` Right [bob, alice]
            presentOf elected `shouldBe` Right [bob]
        it "the new admin removes the silent one" $ do
            let buried =
                    run
                        1
                        elected
                        [ propose 40 bob "6" (Remove alice)
                        , approve 40 bob "6"
                        , sign 48 bob
                        ]
            membersOf buried `shouldBe` Right [carol, bob]
            adminsOf buried `shouldBe` Right [bob]
        it "one member alone elects itself" $
            adminsOf
                ( run
                    1
                    lone
                    [ propose 31 bob "5" (Elect bob)
                    , approve 31 bob "5"
                    , sign 39 bob
                    ]
                )
                `shouldBe` Right [bob, alice]

    describe "a proposal judged against the admins of the moment" $ do
        let seven =
                five month
                    <> [ add 0 alice gina
                       , propose 0 alice "6" (Grant gina)
                       , approve 0 bob "6"
                       , approve 0 carol "6"
                       , approve 0 dave "6"
                       , add 0 alice hank
                       , propose 0 alice "7" (Grant hank)
                       , approve 0 bob "7"
                       , approve 0 carol "7"
                       , approve 0 dave "7"
                       ]
            revoking i x second =
                [ propose 31 alice i (Revoke x)
                , approve 31 bob i
                , approve 31 second i
                ]
            dwindling =
                run 1 (founded 1 (seven <> [add 0 alice frank])) $
                    [ sign 25 alice
                    , sign 25 bob
                    , sign 25 carol
                    , sign 25 dave
                    , propose 31 alice "10" (Remove frank)
                    , approve 31 bob "10"
                    ]
                        <> revoking "11" erin carol
                        <> revoking "12" gina carol
                        <> revoking "13" hank carol
                        <> revoking "14" carol dave
                        <> revoking "15" dave carol
        it "does not wait while one of four present approves" $
            dues dwindling
                `shouldBe` Right (Nothing : replicate 5 (Just 39))
        it "cannot be stopped by the target signing" $
            membersOf (run 1 dwindling [sign 32 frank, sign 38 frank])
                `shouldBe` Right
                    [frank, hank, gina, erin, dave, carol, bob, alice]
        it "passes once the admins are two" $ do
            let after39 = run 1 dwindling [sign 39 alice]
            membersOf after39
                `shouldBe` Right
                    [hank, gina, erin, dave, carol, bob, alice]
            adminsOf after39 `shouldBe` Right [bob, alice]
            refusal 1 dwindling (sign 39 frank)
                `shouldBe` Just NotAMember

    describe "settings changed by vote" $ do
        let trio = founded 1 (three month)
            shorter =
                run
                    1
                    trio
                    [ propose 1 alice "5" (Configure (cfg 10 3))
                    , approve 1 bob "5"
                    ]
            silently =
                run
                    1
                    trio
                    [ propose 31 alice "5" (Configure (cfg 30 2))
                    , approve 31 bob "5"
                    ]
        it "takes effect with a majority of all, not before" $ do
            configOf shorter `shouldBe` Right month
            configOf (run 1 shorter [approve 1 carol "5"])
                `shouldBe` Right (cfg 10 3)
        it "waits under the old wait through silence" $ do
            dues silently `shouldBe` Right [Just 39]
            configOf (run 1 silently [sign 38 alice])
                `shouldBe` Right month
            configOf (run 1 silently [sign 39 alice])
                `shouldBe` Right (cfg 30 2)
        it "refuses invalid parameters" $ do
            let fresh = Right emptyGroup
            mapM_
                ( \c ->
                    refusal 1 fresh (create 0 alice c)
                        `shouldBe` Just InvalidConfig
                )
                [cfg 30 1, cfg 1 7, Config 30 7 (AtLeast 0 1) 1]
            refusal 1 trio (propose 1 alice "5" (Configure (cfg 1 7)))
                `shouldBe` Just InvalidConfig

    describe "the last admin and fresh times" $ do
        let lone =
                founded
                    1
                    [ create 0 alice month
                    , add 0 alice bob
                    , add 0 alice carol
                    ]
            at now m =
                lone >>= \g -> () <$ offer 1 now g m
        it "keeps the last admin from leaving members behind" $
            refusal 1 lone (leave 1 alice) `shouldBe` Just LastAdmin
        it "refuses a time outside the clock's tolerance" $ do
            at 4 (sign 5 bob) `shouldBe` Left TimeAhead
            at 7 (sign 5 bob) `shouldBe` Left TimeTooOld
            at 6 (sign 5 bob) `shouldBe` Right ()
        it "refuses a time before the group's last action" $
            refusal 1 (run 1 lone [sign 9 bob]) (sign 8 carol)
                `shouldBe` Just TimeBeforeLast

    describe "cancelling an election" $ do
        let electing =
                run
                    1
                    ( founded
                        1
                        (two month <> [add 0 alice carol])
                    )
                    [ propose 31 carol "5" (Elect carol)
                    , approve 31 carol "5"
                    ]
        it "happens on any admin's signature, a leave included" $ do
            dues electing `shouldBe` Right [Just 39]
            dues (run 1 electing [leave 32 alice])
                `shouldBe` Right []
            adminsOf
                (run 1 electing [leave 32 alice, sign 39 carol])
                `shouldBe` Right [bob]

    describe "an approval does not come back" $ do
        let approved =
                run
                    1
                    ( founded
                        1
                        (three month <> [add 0 alice dave])
                    )
                    [ propose 1 alice "5" (Remove dave)
                    , approve 1 bob "5"
                    ]
        it "is kept while its signer stays" $
            approvalsOf approved `shouldBe` Right [[bob]]
        it "is dropped when its signer leaves" $
            approvalsOf (run 1 approved [leave 2 bob])
                `shouldBe` Right [[]]
        it "is dropped when its signer stops being an admin" $
            approvalsOf
                ( run
                    1
                    approved
                    [ propose 2 alice "6" (Revoke bob)
                    , approve 2 carol "6"
                    ]
                )
                `shouldBe` Right [[]]

    it "refuses a second approval and an unknown proposal" $ do
        let approved =
                run
                    1
                    (founded 1 (four month))
                    [ propose 1 alice "5" (Remove dave)
                    , approve 1 bob "5"
                    ]
        refusal 1 approved (approve 2 bob "5")
            `shouldBe` Just AlreadyApproved
        refusal 1 approved (approve 2 bob "9")
            `shouldBe` Just NoSuchProposal

    describe "a removal already waiting" $ do
        let doomed =
                run
                    1
                    ( founded
                        1
                        ( three (cfg 10 5)
                            <> [add 0 alice dave, add 0 alice erin]
                        )
                    )
                    [ propose 11 alice "5" (Remove dave)
                    , approve 12 bob "5"
                    ]
        it "cannot be stopped by its target" $ do
            dues doomed `shouldBe` Right [Just 18]
            dues (run 1 doomed [sign 13 dave])
                `shouldBe` Right [Just 18]
            refusal 1 doomed (sign 18 dave)
                `shouldBe` Just NotAMember
        it "leaves any other member able to rescue the group" $
            adminsOf
                ( run
                    1
                    doomed
                    [ propose 23 erin "6" (Elect erin)
                    , approve 23 erin "6"
                    , sign 29 erin
                    ]
                )
                `shouldBe` Right [erin, carol, bob, alice]

    describe "a silent member's approval" $ do
        let stale =
                run
                    300
                    (founded 300 (three (cfg 600 301)))
                    [ propose 0 alice "5" (Remove carol)
                    , approve 0 carol "5"
                    , sign 500 alice
                    , sign 500 bob
                    ]
        it "is dropped" $ do
            approvalsOf stale `shouldBe` Right [[carol]]
            approvalsOf (run 300 stale [leave 602 bob])
                `shouldBe` Right [[]]
        it "does not return with its signer" $ do
            let back =
                    run 300 stale [leave 602 bob, sign 603 carol]
            membersOf back `shouldBe` Right [carol, alice]
            presentOf back `shouldBe` Right [carol, alice]
    describe "the whole wait after the group can see it" $ do
        let duo = founded 300 (two (cfg 600 301))
            stamped t g m =
                g >>= \g' -> stepGroup <$> offer 300 t g' m
            late =
                foldl'
                    (stamped 1000)
                    duo
                    [ sign 700 alice
                    , propose 700 alice "5" (Remove bob)
                    , approve 700 alice "5"
                    ]
        it "refuses an old time" $
            (() <$ stamped 1000 duo (propose 11 alice "5" (Remove bob)))
                `shouldBe` Left TimeTooOld
        it "counts the wait from the latest time accepted" $ do
            dues late `shouldBe` Right [Just 1301]
            membersOf (run 300 late [sign 1001 alice])
                `shouldBe` Right [bob, alice]
            dues (run 300 late [sign 1001 alice, sign 1002 bob])
                `shouldBe` Right [Nothing]
            membersOf
                (run 300 late [sign 1001 alice, sign 1300 alice])
                `shouldBe` Right [bob, alice]
            membersOf
                (run 300 late [sign 1001 alice, sign 1301 alice])
                `shouldBe` Right [alice]

    it "drops silent votes so that they do not beat present ones" $ do
        let fading =
                run
                    1
                    (founded 1 (five (cfg 10 5) <> [add 0 alice frank]))
                    [ propose 0 alice "5" (Remove frank)
                    , approve 0 bob "5"
                    , approve 0 carol "5"
                    , sign 10 alice
                    , sign 10 dave
                    , sign 10 erin
                    , approve 11 erin "5"
                    ]
        approvalsOf fading `shouldBe` Right [[erin]]
        dues fading `shouldBe` Right [Nothing]
        membersOf fading
            `shouldBe` Right [frank, erin, dave, carol, bob, alice]

    it "never brings a silent member back by new settings" $ do
        let lengthened =
                run
                    1
                    ( founded
                        1
                        (three (cfg 10 5) <> [add 0 alice dave])
                    )
                    [ propose 11 alice "5" (Configure (cfg 100 5))
                    , approve 12 alice "5"
                    , sign 18 alice
                    ]
        configOf lengthened `shouldBe` Right (cfg 100 5)
        presentOf lengthened `shouldBe` Right [alice]
        adminsOf
            ( run
                1
                lengthened
                [ propose 19 alice "6" (Grant dave)
                , approve 19 alice "6"
                , sign 25 alice
                ]
            )
            `shouldBe` Right [dave, carol, bob, alice]

    it "fixes a deadline when its wait starts" $ do
        let stricter = Config 10 1 (AtLeast 2 3) 1
            twice =
                run
                    0
                    (founded 0 (two (cfg 10 10)))
                    [ propose 11 alice "5" (Configure (cfg 10 1))
                    , approve 12 alice "5"
                    , propose 13 alice "6" (Configure stricter)
                    , approve 14 alice "6"
                    ]
            signs ts = run 0 twice [sign t alice | t <- ts]
        dues twice `shouldBe` Right [Just 22, Just 24]
        dues (signs [22]) `shouldBe` Right [Just 24]
        configOf (signs [22, 23]) `shouldBe` Right (cfg 10 1)
        configOf (signs [22, 23, 24]) `shouldBe` Right stricter

    quietSpec

    what'sToldSpec

quietSpec :: Spec
quietSpec = describe "a wait needs somebody who signs" $ do
    -- Five admins. Alice proposes to remove Erin, the others sign, and
    -- Bob, the last to sign, alone approves: three of four are needed.
    let lastSigner =
            run
                1
                (founded 1 (five (cfg 14 3)))
                [ propose 1 alice "5" (Remove erin)
                , sign 2 carol
                , sign 2 dave
                , sign 2 erin
                , approve 3 bob "5"
                ]
        readAt t = fmap (fst . advance t)
    it "gets no deadline as the others fall silent" $ do
        dues lastSigner `shouldBe` Right [Nothing]
        presentOf (readAt 17 lastSigner) `shouldBe` Right [bob]
        dues (readAt 17 lastSigner) `shouldBe` Right [Nothing]
        membersOf (readAt 100 lastSigner)
            `shouldBe` membersOf lastSigner
    it "gets none from a later signature that counts another" $
        dues (run 1 lastSigner [sign 20 carol])
            `shouldBe` Right [Nothing]

concernedSpec :: Spec
concernedSpec = describe "the admin concerned has no say" $ do
    let trio = founded 1 (three month)
        withDave = founded 1 (three month <> [add 0 alice dave])
        against =
            run 1 withDave [propose 1 alice "5" (Remove carol)]
        daveSilent mu approvals =
            run 1 (founded 1 (four month)) $
                [ sign 25 bob
                , sign 25 carol
                , propose 31 alice "5" mu
                ]
                    <> approvals
    it "is removed on the other admin's approval" $ do
        let g = run 1 against [approve 1 bob "5"]
        adminsOf g `shouldBe` Right [bob, alice]
        membersOf g `shouldBe` Right [dave, bob, alice]
    it "may approve, without being counted" $ do
        let g = run 1 against [approve 1 carol "5"]
        approvalsOf g `shouldBe` Right [[carol]]
        adminsOf g `shouldBe` Right [carol, bob, alice]
        adminsOf (run 1 g [approve 1 bob "5"])
            `shouldBe` Right [bob, alice]
    it "is not waited for" $ do
        let asked f = fmap (\g -> map (f g) (proposals g))
        asked awaited against `shouldBe` Right [[bob]]
        asked electorate against `shouldBe` Right [[bob, alice]]
    it "still needs somebody besides the proposer" $
        refusal 1 against (approve 1 alice "5")
            `shouldBe` Just OwnProposal
    it "has no say on the end of their admin role either" $
        adminsOf
            ( run
                1
                trio
                [ propose 1 alice "5" (Revoke carol)
                , approve 1 bob "5"
                ]
            )
            `shouldBe` Right [bob, alice]
    it "leaves the removal of a plain member as it was" $
        membersOf
            ( run
                1
                withDave
                [ propose 1 alice "5" (Remove dave)
                , approve 1 bob "5"
                ]
            )
            `shouldBe` Right [dave, carol, bob, alice]
    it "takes a majority of the three others among four" $ do
        let g =
                run
                    1
                    (founded 1 (four month))
                    [ propose 1 alice "5" (Remove dave)
                    , approve 1 bob "5"
                    ]
        adminsOf g `shouldBe` Right [dave, carol, bob, alice]
        adminsOf (run 1 g [approve 1 dave "5"])
            `shouldBe` Right [dave, carol, bob, alice]
        adminsOf (run 1 g [approve 1 carol "5"])
            `shouldBe` Right [carol, bob, alice]
    it "takes two of the four others among five" $ do
        let g =
                run
                    1
                    (founded 1 (five month))
                    [ propose 1 alice "5" (Remove erin)
                    , approve 1 bob "5"
                    ]
        adminsOf g `shouldBe` Right [erin, dave, carol, bob, alice]
        adminsOf (run 1 g [approve 1 carol "5"])
            `shouldBe` Right [dave, carol, bob, alice]
    it "has its say again when the admins are two" $ do
        let consented =
                run
                    1
                    trio
                    [ propose 1 alice "5" (Remove carol)
                    , approve 1 carol "5"
                    ]
            unanswered =
                run
                    1
                    trio
                    [ propose 1 alice "5" (Remove carol)
                    , leave 2 bob
                    ]
        membersOf (run 1 consented [leave 2 bob])
            `shouldBe` Right [alice]
        dues unanswered `shouldBe` Right [Nothing]
        membersOf unanswered `shouldBe` Right [carol, alice]
        membersOf (run 1 unanswered [approve 3 carol "5"])
            `shouldBe` Right [alice]
    it "counts as present while another admin is silent" $ do
        let silentBob =
                run
                    1
                    trio
                    [ sign 25 alice
                    , sign 25 carol
                    , propose 31 alice "5" (Remove carol)
                    ]
        refusal 1 silentBob (approve 31 alice "5")
            `shouldBe` Just OwnProposal
        adminsOf (run 1 silentBob [approve 40 bob "5"])
            `shouldBe` Right [bob, alice]
    it "is removed after the wait when silent with the others" $ do
        let lone =
                run
                    1
                    trio
                    [ propose 31 alice "5" (Remove carol)
                    , approve 31 alice "5"
                    ]
        dues lone `shouldBe` Right [Just 39]
        adminsOf (run 1 lone [sign 39 alice])
            `shouldBe` Right [bob, alice]
        dues (run 1 lone [sign 33 carol]) `shouldBe` Right [Nothing]
        dues (run 1 lone [sign 33 bob]) `shouldBe` Right [Nothing]
    it "is left out of the majority of those present" $
        forM_ [Remove carol, Revoke carol] $ \mu -> do
            let present = daveSilent mu [approve 31 bob "5"]
            dues present `shouldBe` Right [Just 39]
            adminsOf (run 1 present [sign 39 alice])
                `shouldBe` Right [dave, bob, alice]
    it "adds no approval among those present" $
        forM_ [Remove carol, Revoke carol] $ \mu ->
            dues (daveSilent mu [approve 31 carol "5"])
                `shouldBe` Right [Nothing]
    it "cancels a wait by coming back, say or no say" $
        forM_ [Remove carol, Revoke carol] $ \mu -> do
            let proposer =
                    run
                        1
                        trio
                        [ propose 31 alice "5" mu
                        , approve 31 alice "5"
                        ]
            dues proposer `shouldBe` Right [Just 39]
            dues (run 1 proposer [sign 32 carol])
                `shouldBe` Right [Nothing]
    it "does not turn their presence into an approval" $
        forM_ [Remove carol, Revoke carol] $ \mu ->
            dues
                ( run
                    1
                    trio
                    [ sign 25 carol
                    , propose 31 alice "5" mu
                    , approve 31 carol "5"
                    ]
                )
                `shouldBe` Right [Nothing]
    it "cannot end their own admin role alone, only leave" $ do
        let stepping =
                run
                    1
                    trio
                    [ propose 31 alice "5" (Revoke alice)
                    , approve 31 alice "5"
                    ]
        dues stepping `shouldBe` Right [Nothing]
        adminsOf (run 1 stepping [leave 32 alice])
            `shouldBe` Right [carol, bob]
        adminsOf
            ( run
                1
                trio
                [ propose 1 alice "5" (Revoke alice)
                , approve 1 bob "5"
                ]
            )
            `shouldBe` Right [carol, bob]

what'sToldSpec :: Spec
what'sToldSpec = describe "what the application is told" $ do
    let all3 = [carol, bob, alice]
        most = (2, 3)
    it "tells the silences that passed, then the return" $
        passedBy
            1
            (run 1 (founded 1 (three (cfg 10 5))) [vote 5 alice])
            (sign 12 bob)
            `shouldBe` Right
                [
                    ( WentSilent [carol, bob]
                    , (all3, all3, all3)
                    , (all3, all3, [alice])
                    , most
                    )
                ,
                    ( CameBack bob
                    , (all3, all3, [alice])
                    , (all3, all3, [bob, alice])
                    , most
                    )
                ]
    it "silences together those who fall at one instant" $ do
        let all4 = [dave, carol, bob, alice]
            quiet =
                run
                    300
                    ( founded
                        300
                        (three (cfg 600 301) <> [add 0 alice dave])
                    )
                    [sign 300 dave]
        passedBy 300 quiet (sign 602 dave)
            `shouldBe` Right
                [
                    ( WentSilent [carol, bob, alice]
                    , (all4, all3, all3)
                    , (all4, all3, [])
                    , most
                    )
                ]
    it "tells a new threshold when it takes effect" $ do
        let lower = Config 600 301 (AtLeast 1 2) 1
            retuned =
                run
                    300
                    (founded 300 (three (cfg 600 301)))
                    [ vote 500 alice
                    , sign 500 bob
                    , propose 602 alice "5" (Configure lower)
                    , approve 603 bob "5"
                    , sign 900 alice
                    , sign 900 bob
                    ]
            pair = (all3, all3, [bob, alice])
        dues retuned `shouldBe` Right [Just 1204]
        passedBy 300 retuned (sign 1205 carol)
            `shouldBe` Right
                [ (Configured, pair, pair, (2, 3))
                ,
                    ( CameBack carol
                    , pair
                    , (all3, all3, all3)
                    , (2, 3)
                    )
                ]

-- | An application that keeps what it was told and refuses @13@.
recording :: AppRules [Either Change Text]
recording =
    AppRules
        { appStart = []
        , appChange = \h s -> s <> [Left (change h)]
        , appJudge = \_ _ view who d s ->
            if d == "13" || not (View.isAdmin who view || who == bob)
                then Left (AppRefusal "unlucky" "thirteen")
                else Right (s <> [Right who])
        }

applicationSpec :: Spec
applicationSpec = describe "the application" $ do
    let lone =
            founded
                1
                [create 0 alice month, add 0 alice bob]
        applied m =
            either (error . show) pure $
                lone >>= \g -> offer 1 (moveTime m) g m
        judged m = do
            stepped <- applied m
            pure $ applyStep recording m stepped []
    it "is asked about its own data, and may refuse it" $ do
        r <- judged (act 1 bob (App "13"))
        r `shouldBe` Left (AppRefusal "unlucky" "thirteen")
    it "judges with its signer present, silences first" $ do
        r <- judged (act 40 alice (App "7"))
        r
            `shouldBe` Right
                [ Left (WentSilent [bob, alice])
                , Left (CameBack alice)
                , Right alice
                ]
    it "is told a membership change it cannot refuse" $ do
        r <- judged (leave 1 bob)
        r `shouldBe` Right [Left (Removed bob)]

there :: Address
there = either (error . show) id (address "there.example")

takeBackSpec :: Spec
takeBackSpec = describe "the proposer takes a proposal back" $ do
    let team = founded 1 (five month)
        open =
            run
                1
                team
                [ propose 1 alice "9" (Remove erin)
                , approve 1 bob "9"
                ]
        back = run 1 open [withdraw 2 alice "9"]
        rest g =
            (groupRoster g, config g, place g, acceptedKey g)
    it "ends it, also after others approved it" $ do
        approvalsOf open `shouldBe` Right [[bob]]
        approvalsOf back `shouldBe` Right []
    it "changes nothing else" $
        fmap rest back `shouldBe` fmap rest open
    it "is refused to another admin and to a member" $ do
        refusal 1 open (withdraw 2 bob "9")
            `shouldBe` Just NotProposer
        refusal
            1
            (run 1 open [add 1 alice frank])
            (withdraw 2 frank "9")
            `shouldBe` Just NotProposer
    it "is refused for a proposal that is not open" $ do
        refusal 1 open (withdraw 2 alice "8")
            `shouldBe` Just NoSuchProposal
        refusal 1 back (withdraw 3 alice "9")
            `shouldBe` Just NoSuchProposal
    it "leaves nothing to approve" $
        refusal 1 back (approve 3 carol "9")
            `shouldBe` Just NoSuchProposal
    it "lets the same be proposed again, with no approvals" $
        approvalsOf
            (run 1 back [propose 3 alice "10" (Remove erin)])
            `shouldBe` Right [[]]
    it "takes back every kind of change"
        $ forM_
            [ Grant frank
            , Revoke bob
            , Remove bob
            , Configure (cfg 60 8)
            , MoveTo there otherKey
            , Accept otherKey
            ]
        $ \m -> do
            let asked =
                    run
                        1
                        team
                        [ add 0 alice frank
                        , propose 1 alice "9" m
                        ]
            dues (run 1 asked [withdraw 2 alice "9"])
                `shouldBe` Right []
    it "takes back an election, by the member who made it" $ do
        let lone =
                founded
                    1
                    [ create 0 alice month
                    , add 0 alice bob
                    , add 0 alice carol
                    ]
            away = run 1 lone [propose 95 bob "5" (Elect bob)]
        refusal 1 away (withdraw 96 carol "5")
            `shouldBe` Just NotProposer
        dues (run 1 away [withdraw 96 bob "5"]) `shouldBe` Right []
    describe "a decision that is waiting" $ do
        let pendingRemoval =
                run
                    1
                    (founded 1 (two month))
                    [ propose 40 alice "5" (Remove bob)
                    , approve 40 alice "5"
                    ]
        it "can be taken back before its wait is over" $ do
            dues pendingRemoval `shouldBe` Right [Just 48]
            membersOf
                (run 1 pendingRemoval [withdraw 47 alice "5", sign 60 alice])
                `shouldBe` Right [bob, alice]
        it "has taken effect once its wait is over" $ do
            refusal 1 pendingRemoval (withdraw 48 alice "5")
                `shouldBe` Just NoSuchProposal
            membersOf (run 1 pendingRemoval [sign 48 alice])
                `shouldBe` Right [alice]

wireSpec :: Spec
wireSpec = describe "payloads on the wire" $ do
    prop "decode what they encode" $
        forAll genPayload $ \p ->
            decodePayload (encodePayload p) === Right p
    prop "a threshold is valid iff it asks between 1 and n" $
        forAll genRule $ \r ->
            forAll (fromInteger <$> choose (1, 40)) $ \n ->
                thresholdValid r ==>
                    thresholdCount r n >= 1
                        && thresholdCount r n <= n

genRule :: Gen ThresholdRule
genRule = do
    den <- fromInteger <$> choose (1, 9)
    num <- fromInteger <$> choose (0, 9)
    elements [AtLeast num den, MoreThan num den]

genConfig :: Gen Config
genConfig =
    Config
        <$> choose (5, 30)
        <*> choose (2, 30)
        <*> elements [MoreThan 1 2, AtLeast 2 3]
        <*> pure 1

genMutation :: [Text] -> Gen Mutation
genMutation who =
    oneof
        [ Remove <$> elements who
        , Grant <$> elements who
        , Revoke <$> elements who
        , Elect <$> elements who
        , Configure <$> genConfig
        , Accept <$> elements [testKey, otherKey]
        ]

genPayload :: Gen Payload
genPayload =
    oneof
        [ (`Genesis` testKey) <$> genConfig
        , Add <$> elements people
        , Propose <$> genMutation people
        , Approve <$> elements ["1", "2"]
        , Withdraw <$> elements ["1", "2"]
        , pure Leave
        , pure Present
        , pure (App "data")
        ]

people :: [Text]
people = [alice, bob, carol, dave, erin]

-- | The skew of generated histories.
skew1 :: Integer
skew1 = 1

{- | A move against the group as it stands at the move's time: mostly one
the rules admit, sometimes anything at all.
-}
genMove :: Group -> Int -> Gen Move
genMove g n = do
    let Config{silence} = config g
    dt <-
        frequency
            [ (12, choose (0, 2))
            , (3, choose (silence `div` 2, silence))
            , (3, choose (silence + 1, 2 * silence))
            ]
    let t = lastTime g + dt
        (settled, _) = advance t g
    (who, payload) <-
        frequency [(9, genSensible settled), (1, genAnything g)]
    pure $ Move (T.pack (show n)) who t payload

-- | Anybody, anything: most of these are refused.
genAnything :: Group -> Gen (Text, Payload)
genAnything g = do
    who <- elements people
    payload <-
        oneof
            [ Add <$> elements people
            , Propose <$> genMutation people
            , Approve <$> elements ("0" : map proposalId (proposals g))
            , Withdraw <$> elements ("0" : map proposalId (proposals g))
            , pure Leave
            , pure Present
            ]
    pure (who, payload)

-- | What a member of the group could well do now.
genSensible :: Group -> Gen (Text, Payload)
genSensible g
    | null ms = genAnything g
    | otherwise =
        frequency
            [ (weight, elements choices)
            | (weight, choices) <- offers
            , not (null choices)
            ]
  where
    ms = members (groupRoster g)
    as = admins (groupRoster g)
    plain = filter (`notElem` as) ms
    others = filter (`notElem` ms) people
    -- a group that lost its only member has no further history
    removable = if length ms > 1 then ms else []
    candidates = if null (presentAdmins g) then plain else []
    offers =
        [ (14, approving)
        , (6, by as (Propose . Grant) plain)
        , (5, by ms (Propose . Elect) candidates)
        , (2, by as (Propose . Remove) removable)
        , (1, by as (Propose . Revoke) as)
        , (4, by as Add others)
        , (4, [(x, Present) | x <- ms])
        , (1, [(x, Leave) | x <- removable])
        , (1, [(proposer q, Withdraw (proposalId q)) | q <- proposals g])
        , (1, [(x, Propose (Configure (config g))) | x <- as])
        ]
    by signers payload targets =
        [(s, payload x) | s <- signers, x <- targets]
    approving =
        [ (x, Approve proposalId)
        | Proposal{proposalId, proposer, mutation, approvals} <-
            proposals g
        , let electing = isElect mutation
        , not electing || null (presentAdmins g)
        , let present =
                if electing
                    then presentMembers g
                    else presentAdmins g
        , x <- if electing then ms else as
        , x `notElem` approvals
        , x /= proposer || present == [x]
        ]
    isElect = \case
        Elect _ -> True
        _ -> False

{- | A group reached by admitted moves only, and what its history went
through.
-}
data History = History
    { reached :: Group
    , decisionWaited :: Bool
    -- ^ At some point a proposal had a deadline
    , nobodyInCharge :: Bool
    -- ^ At some moment the group had members and no admin present
    }
    deriving stock (Show)

waiting, leaderless :: Group -> Bool
waiting = any (isJust . due) . proposals
leaderless g =
    not (null (members (groupRoster g))) && null (presentAdmins g)

-- | Was there a moment with no admin present while this step was taken?
passedVacant :: Stepped -> Bool
passedVacant Stepped{passed} =
    or
        [ not (null (View.members v)) && null (View.admins v)
        | Happening _ _ v _ <- passed
        ]

{- | A history of up to 80 admitted moves. Some end where the walk ends,
some go on until a decision waits or until no admin is present, so that
the groups the properties look at are often of those kinds.
-}
genHistory :: Gen History
genHistory = do
    stop <-
        frequency
            [(1, pure (const True)), (2, pure waiting), (2, pure leaderless)]
    genHistoryUntil stop

-- | A history that goes on until @stop@ holds, if it can.
genHistoryUntil :: (Group -> Bool) -> Gen History
genHistoryUntil stop = do
    c <- genConfig
    founder <- elements people
    size <- choose (15, 80)
    let start =
            either (error . show) id $
                founded skew1 [create 0 founder c]
    walk size (200 :: Int) (History start False False)
  where
    walk n fuel h@History{reached = g}
        | null (members (groupRoster g)) = pure h
        | n <= 0 && (stop g || fuel <= 0) = pure h
        | otherwise = do
            m <- genMove g fuel
            walk (n - 1 :: Int) (fuel - 1) $
                case offer skew1 (moveTime m) g m of
                    Left _ -> h
                    Right s@Stepped{stepGroup} ->
                        History
                            stepGroup
                            (decisionWaited h || waiting stepGroup)
                            ( nobodyInCharge h
                                || passedVacant s
                                || leaderless stepGroup
                            )

-- | The admin a change is about, when it could take their role away.
concernedBy :: Mutation -> Maybe Text
concernedBy = \case
    Remove x -> Just x
    Revoke x -> Just x
    _ -> Nothing

-- | The removal of an admin among three or more has a deadline.
concernedWaits :: Group -> Bool
concernedWaits g =
    length as >= 3
        && or
            [ x `elem` as
            | Proposal{due = Just _, mutation} <- proposals g
            , Just x <- [concernedBy mutation]
            ]
  where
    as = admins (groupRoster g)

genReachable :: Gen Group
genReachable = reached <$> genHistory

{- | What one member does alone. It signs often enough to stay
present, and reports the group after the wait.
-}
alone
    :: Text
    -> Integer
    -> Group
    -> [Payload]
    -> Either GroupRefusal (Integer, Group)
alone m t0 g0 = go t0 g0
  where
    go t g [] = Right (t, g)
    go t g (pl : rest) = do
        stepped <-
            offer skew1 t g (Move (T.pack ("z" <> show t)) m t pl)
        go (t + 1) (stepGroup stepped) rest

-- | Sign at every silence until no proposal of the member waits.
waitOut
    :: Text
    -> Integer
    -> Group
    -> Either GroupRefusal (Integer, Group)
waitOut m t g =
    case [ d
         | Proposal{proposer, due = Just d} <- proposals g
         , proposer == m
         ] of
        [] -> Right (t, g)
        ds -> do
            let Config{silence} = config g
                -- the last signature was at t - 1: sign again while
                -- still present
                next = min (maximum ds) (t - 1 + silence)
            (t', g') <- alone m (max t next) g [Present]
            waitOut m t' g'

-- | Propose a change alone, approve it if it waits for that, wait.
getsThrough
    :: Text
    -> Integer
    -> Group
    -> Mutation
    -> Either GroupRefusal (Integer, Group)
getsThrough m t g change' = do
    let i = T.pack ("z" <> show t)
    (t1, g1) <- alone m t g [Propose change']
    (t2, g2) <-
        if any ((== i) . proposalId) (proposals g1)
            then alone m t1 g1 [Approve i]
            else Right (t1, g1)
    waitOut m t2 g2

{- | The plan of one member who has lost everybody: come back after
everything due has happened, get elected if not an admin, then
remove every other member.
-}
rescue :: Text -> Group -> Either GroupRefusal (Integer, Group)
rescue m g = do
    let Config{silence} = config g
        longest =
            maximum $
                silence
                    : [ s
                      | Proposal{mutation = Configure Config{silence = s}} <-
                            proposals g
                      ]
        dueTimes = [d | Proposal{due = Just d} <- proposals g]
        back = maximum (lastTime g : dueTimes) + longest + 1
    (t1, g1) <- alone m back g [Present]
    (t2, g2) <-
        if m `elem` admins (groupRoster g1)
            then Right (t1, g1)
            else getsThrough m t1 g1 (Elect m)
    foldl'
        ( \acc x ->
            acc >>= \(t, g') -> getsThrough m t g' (Remove x)
        )
        (Right (t2, g2))
        (filter (/= m) (members (groupRoster g2)))

{- | Is a removal of this member open, waiting or not? One that is not
waiting yet can still pass, when other changes leave fewer admins.
-}
underRemoval :: Text -> Group -> Bool
underRemoval m g =
    or
        [ x == m
        | Proposal{mutation = Remove x} <- proposals g
        ]

properties :: Spec
properties = modifyMaxSuccess (const 2000) $ do
    prop "histories reach what the rules are about" $
        checkCoverage $
            forAll genHistory $
                \History{decisionWaited, nobodyInCharge} ->
                    cover 20 decisionWaited "a decision waited" $
                        cover
                            20
                            nobodyInCharge
                            "a moment with no admin present"
                            True
    prop "any member with no removal of them open can rescue it" $
        checkCoverage $
            forAll genReachable $ \g ->
                let candidates =
                        filter (not . (`underRemoval` g)) $
                            members (groupRoster g)
                in  not (null candidates) ==>
                        forAll (elements candidates) $ \m ->
                            cover 20 (waiting g) "a decision waits"
                                $ cover
                                    20
                                    (leaderless g)
                                    "no admin present"
                                $ cover
                                    20
                                    (m `notElem` admins (groupRoster g))
                                    "rescuer not an admin"
                                $ case rescue m g of
                                    Left r ->
                                        counterexample (show r) False
                                    Right (_, g') ->
                                        ( members (groupRoster g')
                                        , presentAdmins g'
                                        )
                                            === ([m], [m])
    prop "every reachable group keeps its invariants" $
        checkCoverage $
            forAll genReachable $ \g@Group{groupRoster} ->
                let Roster ms as = groupRoster
                in  cover 20 (waiting g) "a deadline is running" $
                        cover 20 (leaderless g) "no admin present" $
                            conjoin
                                [ counterexample "an admin is no member" $
                                    all (`elem` ms) as
                                , counterexample "members and no admin" $
                                    null ms || not (null as)
                                , counterexample "a member twice" $
                                    nub ms == ms && nub as == as
                                , counterexample "a deadline in the past" $
                                    and
                                        [ d > lastTime g
                                        | Proposal{due = Just d} <-
                                            proposals g
                                        ]
                                ]
    prop "an admin's removal never waits on their own approval" $
        checkCoverage $
            forAll (genHistoryUntil concernedWaits) $
                \History{reached = g} ->
                    let waitingOnThem =
                            [ (x, q)
                            | q@Proposal{due = Just _, mutation} <-
                                proposals g
                            , Just x <- [concernedBy mutation]
                            , x `elem` admins (groupRoster g)
                            , length (admins (groupRoster g)) >= 3
                            ]
                    in  cover
                            5
                            (not (null waitingOnThem))
                            "an admin's removal waits"
                            $ conjoin
                                [ counterexample (show q) $
                                    any
                                        ( \v ->
                                            v /= x
                                                && v
                                                    `elem` approvals q
                                                && ( v /= proposer q
                                                        || presentAdmins g
                                                            == [v]
                                                   )
                                        )
                                        (presentAdmins g)
                                | (x, q) <- waitingOnThem
                                ]
    prop "only its proposer takes an open proposal back, and only that" $
        checkCoverage $
            forAll (genHistoryUntil (not . null . proposals)) $
                \History{reached = g} ->
                    not (null (proposals g)) ==>
                        forAll (elements (proposals g)) $
                            \Proposal{proposalId = i, proposer = by, approvals} ->
                                let now = lastTime g
                                    takes x =
                                        offer skew1 now g (withdraw now x i)
                                    ids = map proposalId . proposals
                                in  cover
                                        10
                                        (not (null approvals))
                                        "approved by somebody"
                                        $ conjoin
                                            [ conjoin
                                                [ counterexample (show x) $
                                                    either
                                                        (=== NotProposer)
                                                        (const (property False))
                                                        (takes x)
                                                | x <- members (groupRoster g)
                                                , x /= by
                                                ]
                                            , case takes by of
                                                Left r ->
                                                    counterexample (show r) False
                                                Right Stepped{stepGroup = g'} ->
                                                    conjoin
                                                        [ property $
                                                            i `notElem` ids g'
                                                        , property $
                                                            all (`elem` ids g) (ids g')
                                                        , groupRoster g'
                                                            === groupRoster g
                                                        , config g' === config g
                                                        , place g' === place g
                                                        ]
                                            ]
    prop "says who may approve as the rules admit and count it" $
        forAll genReachable $ \g ->
            conjoin
                [ counterexample (show (x, q)) $
                    mayApprove x g q
                        === ( isRight (offer skew1 now g (approve now x i))
                                && x `elem` electorate g q
                            )
                | let now = lastTime g
                , q <- proposals g
                , let i = proposalId q
                , x <- people
                ]
    prop "a signer is present after any admitted move" $
        forAll genReachable $ \g ->
            not (null (members (groupRoster g))) ==>
                forAll (genMove g 0) $ \m ->
                    case offer skew1 (moveTime m) g m of
                        Left _ -> property True
                        Right Stepped{stepGroup} ->
                            property $
                                mover m `notElem` map' stepGroup
  where
    map' Group{groupRoster, here} =
        filter (`notElem` here) (members groupRoster)
