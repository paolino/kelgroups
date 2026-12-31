# Checkpoints

!!! note
    This is proved in the model, and the library and the server here do it for
    groups whose content is locked. No application offers it to its members yet,
    and the browser client reads a group only from its whole history.

The history of a group only grows. Its last hash can be proved only with every
action before it, so nothing is ever taken out of it, not even what somebody
wrote to annoy the others. A group that lives long enough can then no longer be
given to another server, and every member's device reads it all again.

A checkpoint is what the group has come to at one action, written out whole.
With it nothing of the history before that action is needed.

## What you get

| You are | You want to | What you get | What you see when it is refused |
|---|---|---|---|
| An admin | move a group that has grown too large | hand over the checkpoint and what was signed since | not enough admins have signed the checkpoint |
| An admin | be rid of what was written to annoy | take it off the page, then make a checkpoint: it is not in it | it is still on the page, so the checkpoint still has it |
| A member | go on after a checkpoint | the same group, accounts and open votes, and less to read | nothing: what is refused after it is what would have been refused before |
| A newcomer | trust what you are shown | see whether the admin who let you in signed the checkpoint, and how many others did | it says who has not |

## How it goes

```mermaid
sequenceDiagram
    participant A as First admin
    participant B as Other admins
    participant S as Server, old or new
    A->>A: make the checkpoint of the last action
    A->>S: sign its hash and its print
    B->>B: make the same checkpoint from the history
    B->>S: sign the same hash and print
    Note over A,S: more admins have signed than have not
    A->>S: the checkpoint and every action since
    S->>S: perform the actions since, by the usual rules
    S->>S: count who signed this checkpoint among them
    S-->>B: the group goes on
```

## What is in it

- The hash of the action it stands at. The next action goes on from it, so the
  line is not broken.
- The group: members, admins, settings, open proposals and approvals, who is
  silent, the server it is on.
- Of everybody who ever took part: the group they are for, the hash of their last
  event, and the keys they can change to. Of who left too. Forgotten, their first
  event would be taken again as of somebody new, and whoever has stolen a key that
  they had since replaced would come back in their name.
- For the members, locked: what the application has come to, the group's key with
  its place, and for whom it was last made.

## Where it is cut

The actions of a group are one line. A member's change of keys is only in their own
history, and nobody can say whether it came before or after somebody else's action.
Two admins could therefore make two different checkpoints of the same action.

So of each person the checkpoint has their history up to their last action in the
group, or their first event if they never acted. A change of keys after that is told
after the checkpoint, with what came later. Who only waits to be let in is not in it.
Cut this way there is one checkpoint for each action, whoever makes it.

## Who has to sign

An admin signs only a checkpoint that their own program has made from the history.
It is enough when more admins have signed than have not, as for the keys a newcomer
is handed. A silent admin is one who has not signed. Once enough, it stays so.

## What it does not give

- Who has only a checkpoint cannot tell what happened before it. Someone who kept the
  old history can always show that it is the right one: it ends with the hash the
  checkpoint names.
- The checkpoint itself says who the admins are. Somebody who makes up a whole group
  makes up its admins too. A newcomer is protected by the admin they know: if that one
  signed, the checkpoint is right.
- Someone who was away since before the checkpoint cannot tell that it goes on from
  what they had seen, unless somebody still has the part between.
- It is only as small as what the group has come to. What can be added and never taken
  off is in every checkpoint.
- A server that never had the group cannot tell its checkpoint from one made up with the
  same identifier. Whoever hands in a made-up one first holds that place on that server.
  Nobody of the group is deceived by it, since the admins they know have not signed it;
  whoever runs the server can take it away, or the group goes to another one.
- A server that had the group works out itself what the group was at the action the
  checkpoint stands at, and refuses one that says anything else. It keeps its own
  history and only adds what came after. Of a checkpoint made after all it has recorded
  it cannot tell whether it goes on from there, and refuses it.

## In the model

| What holds | Theorem | File in `lean/KelGroups/Sovereign` |
|---|---|---|
| A server with only the checkpoint accepts and refuses what one with the history does | `same_as_with_the_history`, `goes_on_the_same` | `Checkpoint` |
| So does one that has this group alone | `only_the_same` | `Checkpoint` |
| One action, one checkpoint | `one_checkpoint` | `CheckpointCut` |
| Every group can make one, whatever happened in it | `can_be_cut` | `CheckpointAlways` |
| Given with enough signatures, it is the group | `given_is_the_group`, `one_you_trust` | `CheckpointGiven` |
| The members come to the same keys and the same state | `keys_go_on`, `reads_on` | `CheckpointKeys` |
| Who is let in later can open it | `newcomer_opens_it` | `CheckpointKeys` |
