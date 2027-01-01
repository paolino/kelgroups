{- |
Module      : Main
Description : Test suite entry point
Copyright   : (c) 2026 Paolo Veronelli
License     : Apache-2.0
-}
module Main (main) where

import CheckpointSpec qualified
import DiskSpec qualified
import GroupIndexServerSpec qualified
import GroupMembershipServerSpec qualified
import GroupMembershipSpec qualified
import GroupMembershipStoreSpec qualified
import GroupServerSpec qualified
import GroupSpec qualified
import GroupStoreSpec qualified
import InterruptionSpec qualified
import LeaveSpec qualified
import LockedGroupSpec qualified
import LockedSpec qualified
import MemberKelServerSpec qualified
import MemberKelSpec qualified
import MemberKelStoreSpec qualified
import MlKemSpec qualified
import MoveSpec qualified
import NeverStallsSpec qualified
import NewerKindSpec qualified
import PiecesSpec qualified
import ReadAccessServerSpec qualified
import SaidSpec qualified
import ServerIdentitySpec qualified
import ServerRulesSpec qualified
import Test.Hspec (hspec)
import VoteGroupViewSpec qualified
import VotePropertySpec qualified
import VoteWitnessSpec qualified
import WaitingSpec qualified
import WeakKeySpec qualified

main :: IO ()
main = hspec $ do
    MemberKelSpec.spec
    MemberKelStoreSpec.spec
    MemberKelServerSpec.spec
    GroupSpec.spec
    GroupStoreSpec.spec
    InterruptionSpec.spec
    GroupServerSpec.spec
    GroupMembershipSpec.spec
    GroupMembershipStoreSpec.spec
    GroupMembershipServerSpec.spec
    ServerIdentitySpec.spec
    SaidSpec.spec
    GroupIndexServerSpec.spec
    VoteGroupViewSpec.spec
    VoteWitnessSpec.spec
    VotePropertySpec.spec
    NeverStallsSpec.spec
    MoveSpec.spec
    LeaveSpec.spec
    LockedGroupSpec.spec
    CheckpointSpec.spec
    DiskSpec.spec
    LockedSpec.spec
    MlKemSpec.spec
    NewerKindSpec.spec
    PiecesSpec.spec
    ServerRulesSpec.spec
    WaitingSpec.spec
    WeakKeySpec.spec
    ReadAccessServerSpec.spec
