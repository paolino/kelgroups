{- |
Module      : VoteGroupViewSpec
Description : The read-only roster projection the vote machine reads
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0

franchise-is-roster-admins: the franchise is the admins of the view
projected from a sovereign 'KelGroups.Group.Roster', in the roster's
own order, and nothing else. Rosters are obtained from the producer,
'KelGroups.Group.roster' over a chain real group admission built.
-}
module VoteGroupViewSpec
    ( spec
    ) where

import Data.List (sort)
import GroupWorld (Team (..), chainOf, genTeam)
import KelGroups.Group (Roster (Roster), roster)
import KelGroups.Group qualified as Group
import KelGroups.GroupView (groupView)
import KelGroups.GroupView qualified as GV
import KelGroups.Vote.State
    ( Question (..)
    , closureCauseOf
    , franchise
    , franchiseSize
    , isResponsabile
    , verdictOf
    )
import KelGroups.Vote.Types
    ( ClosureCause (..)
    , QuestionKind (..)
    , Verdict (..)
    )
import Test.Hspec (Spec, describe, it, shouldBe)
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
    ( Gen
    , Property
    , counterexample
    , forAll
    , shuffle
    , sublistOf
    , (.&&.)
    , (===)
    )

-- | The view of a roster with every member present.
viewFrom :: Roster -> GV.GroupView
viewFrom (Roster ms as) = groupView ms as ms

genShuffledRoster :: Gen Roster
genShuffledRoster = do
    ms <- sublistOf ["a", "b", "c", "d", "e", "o"] >>= shuffle
    as <- sublistOf ms >>= shuffle
    pure (Roster ms as)

-- | The roster the producer reached for a generated team.
withRoster :: Team -> (Roster -> Property) -> Property
withRoster t k = case chainOf (tGroup t) (tWorld t) of
    Nothing -> counterexample "the team's group is not hosted" (False === True)
    Just ch ->
        let r = roster ch
        in  counterexample (show r) $
                sort (Group.admins r) === sort [tA t, tE t]
                    .&&. sort (Group.members r) === sort [tA t, tB t, tD t, tE t]
                    .&&. k r

spec :: Spec
spec = describe "Vote group view" $ do
    describe "projected from a roster real admission built" $
        modifyMaxSuccess (const 20) $ do
            prop "the franchise is the roster's admins, in its order" $
                forAll genTeam $ \t -> withRoster t $ \r ->
                    franchise (viewFrom r) === Group.admins r

            prop "view membership and admin standing agree with the roster" $
                forAll genTeam $ \t -> withRoster t $ \r ->
                    let v = viewFrom r
                        probes = [tA t, tE t, tB t, tD t, tC t, tU t]
                    in  map (`GV.isMember` v) probes
                            === map (`elem` Group.members r) probes
                            .&&. map (`GV.isAdmin` v) probes
                                === map (`elem` Group.admins r) probes

            prop "the admin count is the number of roster admins" $
                forAll genTeam $ \t -> withRoster t $ \r ->
                    toInteger (GV.adminCount (viewFrom r))
                        === toInteger (length (Group.admins r))

    describe "over rosters of any order" $ do
        prop "the admins keep the roster's own order" $
            forAll genShuffledRoster $ \r ->
                GV.admins (viewFrom r) === Group.admins r

        prop "an admin is a member holding the admin grant" $
            forAll genShuffledRoster $ \r ->
                let v = viewFrom r
                in  and
                        [ GV.isAdmin k v
                            == (k `elem` Group.members r && k `elem` Group.admins r)
                        | k <- ["a", "b", "c", "d", "e", "o", "s"]
                        ]

        prop "the franchise size is the admin count" $
            forAll genShuffledRoster $ \r ->
                let v = viewFrom r
                in  franchiseSize v === GV.adminCount v

        prop "responsabile is admin standing, never mere membership" $
            forAll genShuffledRoster $ \r ->
                let v = viewFrom r
                in  and
                        [ isResponsabile k v == GV.isAdmin k v
                        | k <- ["a", "b", "c", "d", "e", "o", "s"]
                        ]

    describe "an inconsistent roster" $ do
        it "an admin who is not a member is not an admin of the view" $ do
            let v = viewFrom (Roster ["a"] ["a", "ghost"])
            GV.isAdmin "ghost" v `shouldBe` False
            GV.isMember "ghost" v `shouldBe` False
            GV.admins v `shouldBe` ["a"]
            GV.adminCount v `shouldBe` 1

        it "a member without the grant is a member and no admin" $ do
            let v = viewFrom (Roster ["a", "b"] ["a"])
            GV.isMember "b" v `shouldBe` True
            GV.isAdmin "b" v `shouldBe` False

        it "the empty roster has no member, no admin, no franchise" $ do
            let v = viewFrom (Roster [] [])
            GV.admins v `shouldBe` []
            GV.adminCount v `shouldBe` 0
            GV.isMember "a" v `shouldBe` False

    describe "a silent admin" $ do
        let everyone = groupView three three three
            three = ["a", "b", "c"]
            silentB = groupView three three ["a", "c"]
            majorityOf n = n `div` 2 + 1
            question = Question Collective "a"
            verdict = verdictOf majorityOf

        it "keeps the status and loses the franchise" $ do
            GV.hasAdmin "b" silentB `shouldBe` True
            GV.isAdmin "b" silentB `shouldBe` False
            GV.admins silentB `shouldBe` ["a", "c"]
            GV.adminCount silentB `shouldBe` 2
            GV.silentAdmins silentB `shouldBe` ["b"]
            GV.members silentB `shouldBe` three
            GV.present silentB `shouldBe` ["a", "c"]

        it
            "is one of the members who can be present, as those who are no admin"
            $ do
                let v = groupView ["a", "b", "c"] ["a"] ["c", "gone", "a"]
                GV.present v `shouldBe` ["a", "c"]

        it "keeps counting a ballot it cast on a collective question" $ do
            verdict silentB (question ["a", "b"] []) `shouldBe` Positive
            verdict silentB (question [] ["a", "b"]) `shouldBe` Negative

        it "does not let a question pass because a no went silent" $ do
            let two = ["a", "b"]
                bSilent = groupView two two ["a"]
                allOfThem n = n
            verdictOf allOfThem bSilent (question ["a"] ["b"])
                `shouldBe` Open
            verdictOf allOfThem bSilent (question ["b"] ["a"])
                `shouldBe` Open

        it "does not hold a question up when it did not vote" $
            verdictOf (\n -> n) silentB (question ["a", "c"] [])
                `shouldBe` Positive

        it "closes as a plain tally on the ballot it cast" $ do
            closureCauseOf silentB (question ["a", "b"] []) Positive
                `shouldBe` Tally
            closureCauseOf silentB (question [] ["a", "b"]) Negative
                `shouldBe` Tally

        it "is not heard on a permission question while it is silent" $ do
            verdict silentB (Question (Permission "b") "a" ["b"] [])
                `shouldBe` Open
            verdict everyone (Question (Permission "b") "a" ["b"] [])
                `shouldBe` Positive

        it "leaves every question open while every admin is silent" $
            verdictOf
                (const 0)
                (groupView three three [])
                (question [] [])
                `shouldBe` Open
