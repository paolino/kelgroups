/-
  KelGroups.Sovereign.Axioms — every theorem of the model, and the concrete
  witness of the assumptions structure, depends on Lean's standard axioms
  only: no `sorryAx`, no keri-lean axiom. A change in any list fails the build.
-/
import KelGroups.Sovereign.Theorems
import KelGroups.Sovereign.Majority
import KelGroups.Sovereign.Replay
import KelGroups.Sovereign.Promises
import KelGroups.Sovereign.Example
import KelGroups.Sovereign.Place
import KelGroups.Sovereign.Answers
import KelGroups.Sovereign.Kinds
import KelGroups.Sovereign.Locked
import KelGroups.Sovereign.TwoLocks
import KelGroups.Sovereign.Reading
import KelGroups.Sovereign.Keeping
import KelGroups.Sovereign.Countersigned
import KelGroups.Sovereign.Fly
import KelGroups.Sovereign.TakeBack
import KelGroups.Sovereign.OwnRulesExample
import KelGroups.Sovereign.CheckpointKeys
import KelGroups.Sovereign.CheckpointGiven
import KelGroups.Sovereign.CheckpointAlways
import KelGroups.Sovereign.GoingBack

namespace KelGroups.Sovereign

/-- info: 'KelGroups.Sovereign.admit_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms admit_iff

/-- info: 'KelGroups.Sovereign.admit_atomic' depends on axioms: [propext] -/
#guard_msgs in #print axioms admit_atomic

/-- info: 'KelGroups.Sovereign.rotate_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rotate_effect

/-- info: 'KelGroups.Sovereign.admitted_prev_is_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms admitted_prev_is_head

/-- info: 'KelGroups.Sovereign.chain_is_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain_is_line

/-- info: 'KelGroups.Sovereign.replay_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replay_refused

/-- info: 'KelGroups.Sovereign.resend_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms resend_refused

/-- info: 'KelGroups.Sovereign.stale_p_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms stale_p_refused

/-- info: 'KelGroups.Sovereign.stale_after_rotation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stale_after_rotation

/-- info: 'KelGroups.Sovereign.stale_after_action' depends on axioms: [propext] -/
#guard_msgs in #print axioms stale_after_action

/-- info: 'KelGroups.Sovereign.stale_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stale_forever

/-- info: 'KelGroups.Sovereign.admitted_signer_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admitted_signer_member

/-- info: 'KelGroups.Sovereign.admitted_admin_signer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms admitted_admin_signer

/-- info: 'KelGroups.Sovereign.leave_removes_signer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leave_removes_signer

/-- info: 'KelGroups.Sovereign.removed_not_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms removed_not_member

/-- info: 'KelGroups.Sovereign.nonmember_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nonmember_refused

/-- info: 'KelGroups.Sovereign.member_gained_only_by_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms member_gained_only_by_add

/-- info: 'KelGroups.Sovereign.admin_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admin_guard

/-- info: 'KelGroups.Sovereign.becomes_admin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms becomes_admin

/-- info: 'KelGroups.Sovereign.admin_enacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admin_enacts

/-- info: 'KelGroups.Sovereign.keyWorks_anySig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keyWorks_anySig

/-- info: 'KelGroups.Sovereign.le_twice_majority' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms le_twice_majority

/-- info: 'KelGroups.Sovereign.Majority.half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Majority.half

/-- info: 'KelGroups.Sovereign.deadline_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deadline_kept

/-- info: 'KelGroups.Sovereign.passesFull_needs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms passesFull_needs

/-- info: 'KelGroups.Sovereign.passesPresent_needs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms passesPresent_needs

/-- info: 'KelGroups.Sovereign.admin_concerned_cannot_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms admin_concerned_cannot_decide

/-- info: 'KelGroups.Sovereign.advance_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms advance_decides

/-- info: 'KelGroups.Sovereign.judge_decides' depends on axioms: [propext] -/
#guard_msgs in #print axioms judge_decides

/-- info: 'KelGroups.Sovereign.deadline_was_approved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deadline_was_approved

/-- info: 'KelGroups.Sovereign.chain_of_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms chain_of_head

/-- info: 'KelGroups.Sovereign.one_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_answer

/-- info: 'KelGroups.Sovereign.no_surprise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_surprise

/-- info: 'KelGroups.Sovereign.return_restores' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms return_restores

/-- info: 'KelGroups.Sovereign.no_early_lapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_early_lapse

/-- info: 'KelGroups.Sovereign.no_early_lapse_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_early_lapse_reachable

/-- info: 'KelGroups.Sovereign.leave_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leave_admitted

/-- info: 'KelGroups.Sovereign.judge_irrelevant' depends on axioms: [propext] -/
#guard_msgs in #print axioms judge_irrelevant

/-- info: 'KelGroups.Sovereign.app_was_accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms app_was_accepted

/-- info: 'KelGroups.Sovereign.time_never_goes_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms time_never_goes_back

/-- info: 'KelGroups.Sovereign.concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms concrete

/-- info: 'KelGroups.Sovereign.one_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_group

/-- info: 'KelGroups.Sovereign.acts_in_one_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acts_in_one_group

/-- info: 'KelGroups.Sovereign.acts_in_one_group_everywhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms acts_in_one_group_everywhere

/-- info: 'KelGroups.Sovereign.founder_named_no_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms founder_named_no_group

/-- info: 'KelGroups.Sovereign.made_for_another_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms made_for_another_refused

/-- info: 'KelGroups.Sovereign.founder_is_the_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms founder_is_the_group

/-- info: 'KelGroups.Sovereign.perform_copy_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms perform_copy_only

/-- info: 'KelGroups.Sovereign.lives_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lives_reachable

/-- info: 'KelGroups.Sovereign.nothing_after_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nothing_after_move

/-- info: 'KelGroups.Sovereign.only_presence_when_due' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms only_presence_when_due

/-- info: 'KelGroups.Sovereign.started' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms started

/-- info: 'KelGroups.Sovereign.same_after_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_after_move

/-- info: 'KelGroups.Sovereign.nothing_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nothing_lost

/-- info: 'KelGroups.Sovereign.no_quiet_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_quiet_second

/-- info: 'KelGroups.Sovereign.Locked.same_verdict' depends on axioms: [propext] -/
#guard_msgs in #print axioms Locked.same_verdict

/-- info: 'KelGroups.Sovereign.Locked.same_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.same_keys

/-- info: 'KelGroups.Sovereign.Locked.newcomer_finds_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.newcomer_finds_all

/-- info: 'KelGroups.Sovereign.Locked.judged_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Locked.judged_same

/-- info: 'KelGroups.Sovereign.Locked.one_right_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Locked.one_right_change

/-- info: 'KelGroups.Sovereign.Locked.gone_find_nothing_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.gone_find_nothing_new

/-- info: 'KelGroups.Sovereign.Locked.toy_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Locked.toy_tight

/-- info: 'KelGroups.Sovereign.Locked.made_for_present' depends on axioms: [propext] -/
#guard_msgs in #print axioms Locked.made_for_present

/-- info: 'KelGroups.Sovereign.Locked.honest_taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.honest_taken

/-- info: 'KelGroups.Sovereign.Locked.honest_is_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.honest_is_read

/-- info: 'KelGroups.Sovereign.Locked.honest_only_for_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.honest_only_for_present

/-- info: 'KelGroups.Sovereign.Locked.told_right_same_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.told_right_same_keys

/-- info: 'KelGroups.Sovereign.Reading.same_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reading.same_state

/-- info: 'KelGroups.Sovereign.Reading.nobody_stops_it' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reading.nobody_stops_it

/-- info: 'KelGroups.Sovereign.Reading.not_valid_counts_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reading.not_valid_counts_nothing

/-- info: 'KelGroups.Sovereign.Reading.counted_was_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reading.counted_was_right

/-- info: 'KelGroups.Sovereign.TwoLocks.one_lock_is_enough' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.one_lock_is_enough

/-- info: 'KelGroups.Sovereign.TwoLocks.boxKey_bound' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoLocks.boxKey_bound

/-- info: 'KelGroups.Sovereign.TwoLocks.holder_opens' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.holder_opens

/-- info: 'KelGroups.Sovereign.TwoLocks.reader_makes_it_again' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.reader_makes_it_again

/-- info: 'KelGroups.Sovereign.TwoLocks.both_broken_opens' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.both_broken_opens

/-- info: 'KelGroups.Sovereign.TwoLocks.curveAlone_falls' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.curveAlone_falls

/-- info: 'KelGroups.Sovereign.TwoLocks.chained_falls' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.chained_falls

/-- info: 'KelGroups.Sovereign.TwoLocks.openCoins_falls' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.openCoins_falls

/-- info: 'KelGroups.Sovereign.TwoLocks.oneSecret_falls' does not depend on any axioms -/
#guard_msgs in #print axioms TwoLocks.oneSecret_falls

/-- info: 'KelGroups.Sovereign.TwoLocks.gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoLocks.gone

/-- info: 'KelGroups.Sovereign.said_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms said_stays

/-- info: 'KelGroups.Sovereign.honest_never_clashes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms honest_never_clashes

/-- info: 'KelGroups.Sovereign.recorded_is_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms recorded_is_kept

/-- info: 'KelGroups.Sovereign.refusal_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refusal_checked

/-- info: 'KelGroups.Sovereign.refused_by_the_rules' depends on axioms: [propext] -/
#guard_msgs in #print axioms refused_by_the_rules

/-- info: 'KelGroups.Sovereign.founded_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms founded_with

/-- info: 'KelGroups.Sovereign.clash_is_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clash_is_proof

/-- info: 'KelGroups.Sovereign.accepted_by_vote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted_by_vote

/-- info: 'KelGroups.Sovereign.run_reachable' depends on axioms: [propext] -/
#guard_msgs in #print axioms run_reachable

/-- info: 'KelGroups.Sovereign.everything_stays_valid' depends on axioms: [propext] -/
#guard_msgs in #print axioms everything_stays_valid

/-- info: 'KelGroups.Sovereign.every_key_was_promised' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms every_key_was_promised

/-- info: 'KelGroups.Sovereign.nothing_is_taken_unsigned' depends on axioms: [propext] -/
#guard_msgs in #print axioms nothing_is_taken_unsigned

/-- info: 'KelGroups.Sovereign.a_move_changes_no_group' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a_move_changes_no_group

/-- info: 'KelGroups.Sovereign.a_member_moves_to_the_promised_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_member_moves_to_the_promised_key

/-- info: 'KelGroups.Sovereign.each_acts_with_their_own_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms each_acts_with_their_own_key

/-- info: 'KelGroups.Sovereign.the_group_reads_no_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms the_group_reads_no_key

/-- info: 'KelGroups.Sovereign.the_rules_read_no_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms the_rules_read_no_key

/-- info: 'KelGroups.Sovereign.nodup_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nodup_length_le

/-- info: 'KelGroups.Sovereign.landed_no_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms landed_no_place

/-- info: 'KelGroups.Sovereign.enactFull_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enactFull_place

/-- info: 'KelGroups.Sovereign.judge_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms judge_place

/-- info: 'KelGroups.Sovereign.never_half_said' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_half_said

/-- info: 'KelGroups.Sovereign.waits_since' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms waits_since

/-- info: 'KelGroups.Sovereign.a_served_group_takes_no_coming' depends on axioms: [propext] -/
#guard_msgs in #print axioms a_served_group_takes_no_coming

/-- info: 'KelGroups.Sovereign.takes_only_its_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms takes_only_its_own

/-- info: 'KelGroups.Sovereign.waiting_records_only_comings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiting_records_only_comings

/-- info: 'KelGroups.Sovereign.waiting_members_only_come_or_change_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiting_members_only_come_or_change_key

/-- info: 'KelGroups.Sovereign.a_coming_short_of_half_changes_nothing' depends on axioms: [propext] -/
#guard_msgs in #print axioms a_coming_short_of_half_changes_nothing

/-- info: 'KelGroups.Sovereign.there_exactly_from_more_than_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms there_exactly_from_more_than_half

/-- info: 'KelGroups.Sovereign.waiting_is_short_of_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiting_is_short_of_half

/-- info: 'KelGroups.Sovereign.served_from_more_than_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms served_from_more_than_half

/-- info: 'KelGroups.Sovereign.two_admins_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_admins_both

/-- info: 'KelGroups.Sovereign.a_copy_alone_is_not_served' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a_copy_alone_is_not_served

/-- info: 'KelGroups.Sovereign.nothing_stays_approved_by_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nothing_stays_approved_by_all

/-- info: 'KelGroups.Sovereign.filter_sublist_filter' depends on axioms: [propext] -/
#guard_msgs in #print axioms filter_sublist_filter

/-- info: 'KelGroups.Sovereign.landed_approves_nothing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms landed_approves_nothing

/-- info: 'KelGroups.Sovereign.on_arrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms on_arrival

/-- info: 'KelGroups.Sovereign.two_halves_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_halves_share

/--
info: 'KelGroups.Sovereign.a_coming_and_a_change_passed_at_once_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms a_coming_and_a_change_passed_at_once_share

/-- info: 'KelGroups.Sovereign.two_places_two_actions_after_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_places_two_actions_after_one

/-- info: 'KelGroups.Sovereign.the_history_says_where' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms the_history_says_where

/-- info: 'KelGroups.Sovereign.arrived_waits' depends on axioms: [propext] -/
#guard_msgs in #print axioms arrived_waits

/-- info: 'KelGroups.Sovereign.the_questions_that_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms the_questions_that_stay

/-- info: 'KelGroups.Sovereign.waiting_has_a_history' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms waiting_has_a_history

/-- info: 'KelGroups.Sovereign.an_admins_coming_is_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms an_admins_coming_is_recorded

/-- info: 'KelGroups.Sovereign.a_waiting_server_takes_the_longer_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a_waiting_server_takes_the_longer_copy

/-- info: 'KelGroups.Sovereign.a_longer_copy_ends_as_a_first_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_longer_copy_ends_as_a_first_start

/-- info: 'KelGroups.Sovereign.no_copy_once_signed' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_copy_once_signed

/-- info: 'KelGroups.Sovereign.a_left_server_takes_no_less' depends on axioms: [propext] -/
#guard_msgs in #print axioms a_left_server_takes_no_less

/-- info: 'KelGroups.Sovereign.a_left_server_keeps_key_changes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a_left_server_keeps_key_changes

/-- info: 'KelGroups.Sovereign.a_left_server_does_not_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_left_server_does_not_forget

/--
info: 'KelGroups.Sovereign.a_first_start_says_nothing_of_having_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms a_first_start_says_nothing_of_having_left

/-- info: 'KelGroups.Sovereign.a_recorded_coming_is_signed_for' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a_recorded_coming_is_signed_for

/-- info: 'KelGroups.Sovereign.signatures_stay_until_it_arrives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signatures_stay_until_it_arrives

/-- info: 'KelGroups.Sovereign.taken_back_by_its_proposer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taken_back_by_its_proposer

/-- info: 'KelGroups.Sovereign.taking_back_takes_only_that' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taking_back_takes_only_that

/-- info: 'KelGroups.Sovereign.taken_back_for_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taken_back_for_good

/-- info: 'KelGroups.Sovereign.proposer_can_take_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proposer_can_take_back

/-- info: 'KelGroups.Sovereign.open_proposals_standing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_proposals_standing

/-- info: 'KelGroups.Sovereign.advance_leaves_nothing_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms advance_leaves_nothing_due

/-- info: 'KelGroups.Sovereign.OwnRules.keyEvent_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.keyEvent_ok

/-- info: 'KelGroups.Sovereign.OwnRules.follow_extends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.follow_extends

/-- info: 'KelGroups.Sovereign.OwnRules.past_does_not_move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.past_does_not_move

/-- info: 'KelGroups.Sovereign.OwnRules.follow_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.follow_agree

/-- info: 'KelGroups.Sovereign.OwnRules.shown_the_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.shown_the_same

/-- info: 'KelGroups.Sovereign.OwnRules.without_the_version_nothing_is_shown' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.without_the_version_nothing_is_shown

/-- info: 'KelGroups.Sovereign.OwnRules.without_the_version_nothing_is_taken' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.without_the_version_nothing_is_taken

/-- info: 'KelGroups.Sovereign.OwnRules.some_extends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.some_extends

/-- info: 'KelGroups.Sovereign.OwnRules.taken_by_the_newer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.taken_by_the_newer

/-- info: 'KelGroups.Sovereign.OwnRules.one_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.one_answer

/-- info: 'KelGroups.Sovereign.OwnRules.kept_through_every_version' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.kept_through_every_version

/-- info: 'KelGroups.Sovereign.OwnRules.metBy_member' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.metBy_member

/-- info: 'KelGroups.Sovereign.OwnRules.never_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.never_back

/-- info: 'KelGroups.Sovereign.OwnRules.app_never_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.app_never_back

/-- info: 'KelGroups.Sovereign.OwnRules.lately_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.lately_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.records_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.records_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.starts_append' does not depend on any axioms -/
#guard_msgs in #print axioms OwnRules.starts_append

/-- info: 'KelGroups.Sovereign.OwnRules.keysOk_grows' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.keysOk_grows

/-- info: 'KelGroups.Sovereign.OwnRules.placed_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.placed_grows

/-- info: 'KelGroups.Sovereign.OwnRules.judged_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.judged_grows

/-- info: 'KelGroups.Sovereign.OwnRules.judged_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.judged_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.upd_grows' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.upd_grows

/-- info: 'KelGroups.Sovereign.OwnRules.the_keys_of_a_copy_are_judged_the_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.the_keys_of_a_copy_are_judged_the_same

/-- info: 'KelGroups.Sovereign.OwnRules.judged_by_the_newer' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.judged_by_the_newer

/-- info: 'KelGroups.Sovereign.OwnRules.home_of_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.home_of_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.lately_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.lately_mono

/-- info: 'KelGroups.Sovereign.OwnRules.serve_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.serve_ok

/-- info: 'KelGroups.Sovereign.OwnRules.lately_served' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.lately_served

/-- info: 'KelGroups.Sovereign.OwnRules.follow_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.follow_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.nobody_is_locked_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.nobody_is_locked_out

/-- info: 'KelGroups.Sovereign.OwnRules.follow_today' does not depend on any axioms -/
#guard_msgs in #print axioms OwnRules.follow_today

/-- info: 'KelGroups.Sovereign.OwnRules.stays_snoc' does not depend on any axioms -/
#guard_msgs in #print axioms OwnRules.stays_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.group_today' does not depend on any axioms -/
#guard_msgs in #print axioms OwnRules.group_today

/-- info: 'KelGroups.Sovereign.OwnRules.stays_now' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.stays_now

/-- info: 'KelGroups.Sovereign.OwnRules.changes_right_today' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.changes_right_today

/-- info: 'KelGroups.Sovereign.OwnRules.changes_as_today' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.changes_as_today

/-- info: 'KelGroups.Sovereign.OwnRules.actions_as_today' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.actions_as_today

/-- info: 'KelGroups.Sovereign.OwnRules.identities_as_today' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.identities_as_today

/-- info: 'KelGroups.Sovereign.OwnRules.app_version_today' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.app_version_today

/-- info: 'KelGroups.Sovereign.OwnRules.tip_snoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.tip_snoc

/-- info: 'KelGroups.Sovereign.OwnRules.keeping_takes' does not depend on any axioms -/
#guard_msgs in #print axioms OwnRules.keeping_takes

/-- info: 'KelGroups.Sovereign.OwnRules.no_change_stops_a_member' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.no_change_stops_a_member

/-- info: 'KelGroups.Sovereign.OwnRules.one_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.one_change

/-- info: 'KelGroups.Sovereign.OwnRules.everybody_goes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.everybody_goes_on

/-- info: 'KelGroups.Sovereign.OwnRules.stuck' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRules.stuck

/-- info: 'KelGroups.Sovereign.OwnRules.Example.newer_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.Example.newer_extends

/-- info: 'KelGroups.Sovereign.OwnRules.Example.two_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.Example.two_keeps

/-- info: 'KelGroups.Sovereign.OwnRules.Example.any_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.Example.any_checks

/-- info: 'KelGroups.Sovereign.OwnRules.Example.one_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.Example.one_checks

/-- info: 'KelGroups.Sovereign.OwnRules.Example.two_takes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.Example.two_takes

/-- info: 'KelGroups.Sovereign.OwnRules.Example.hard_does_not_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OwnRules.Example.hard_does_not_keep

/-- info: 'KelGroups.Sovereign.Locked.one_right_change_finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.one_right_change_finds

/-- info: 'KelGroups.Sovereign.Locked.signed_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.signed_nodup

/-- info: 'KelGroups.Sovereign.Locked.one_honest_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.one_honest_word

/-- info: 'KelGroups.Sovereign.Locked.majority_signed_keys_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Locked.majority_signed_keys_right

/-- info: 'KelGroups.Sovereign.Locked.honest_word_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Locked.honest_word_counts

/-- info: 'KelGroups.Sovereign.same_as_with_the_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_as_with_the_history

/-- info: 'KelGroups.Sovereign.goes_on_the_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_on_the_same

/-- info: 'KelGroups.Sovereign.only_the_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms only_the_same

/-- info: 'KelGroups.Sovereign.one_checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_checkpoint

/-- info: 'KelGroups.Sovereign.can_be_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms can_be_cut

/-- info: 'KelGroups.Sovereign.one_you_trust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_you_trust

/-- info: 'KelGroups.Sovereign.given_is_the_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms given_is_the_group

/-- info: 'KelGroups.Sovereign.vouched_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vouched_nodup

/-- info: 'KelGroups.Sovereign.Locked.keys_go_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.keys_go_on

/-- info: 'KelGroups.Sovereign.Locked.a_piece_is_read_the_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Locked.a_piece_is_read_the_same

/-- info: 'KelGroups.Sovereign.Locked.same_key_in_force' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.same_key_in_force

/-- info: 'KelGroups.Sovereign.Locked.newcomer_opens_it' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Locked.newcomer_opens_it

/-- info: 'KelGroups.Sovereign.Locked.made_for_goes_on' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Locked.made_for_goes_on

/-- info: 'KelGroups.Sovereign.Reading.reads_on' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Reading.reads_on

/-- info: 'KelGroups.Sovereign.goes_back_only_with_the_admins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms goes_back_only_with_the_admins

/-- info: 'KelGroups.Sovereign.never_back_unasked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms never_back_unasked

/-- info: 'KelGroups.Sovereign.a_replaced_key_stays_replaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms a_replaced_key_stays_replaced

/-- info: 'KelGroups.Sovereign.a_few_admins_never_take_it_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_few_admins_never_take_it_back

/-- info: 'KelGroups.Sovereign.two_ways_back_share_an_admin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two_ways_back_share_an_admin

/-- info: 'KelGroups.Sovereign.given_back_nothing_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms given_back_nothing_goes

/-- info: 'KelGroups.Sovereign.another_history_is_not_given_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms another_history_is_not_given_back

/-- info: 'KelGroups.Sovereign.started_over_it_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms started_over_it_waits

/-- info: 'KelGroups.Sovereign.nothing_is_put_away_by_itself' depends on axioms: [propext] -/
#guard_msgs in #print axioms nothing_is_put_away_by_itself

end KelGroups.Sovereign
