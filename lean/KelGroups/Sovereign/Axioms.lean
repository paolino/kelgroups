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

/-- info: 'KelGroups.Sovereign.started' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

end KelGroups.Sovereign
