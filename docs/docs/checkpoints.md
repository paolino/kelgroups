# Checkpoints

!!! note
    This is proved in the model, and the library and the server here do it for
    groups whose content is locked. An application can have its members' devices
    go on from their own checkpoint; none begins yet from one that others signed,
    and the browser client here reads a group only from its whole history.

The history of a group is the proof of everything in it: who the members and the
admins are, and what they came to. It only grows, and nothing is ever taken out
of it. The server keeps all of it, and a group goes to another server with all of it.

A checkpoint is what the group has come to at one action, written out whole. It
lets a device show the group before it has read the history, and forget the
history once it has read it. It never stands in for the history: who has not
checked the one has only the word of those who signed the other.

## What you get

| You are | You want to | What you get | What you see when it is refused |
|---|---|---|---|
| A newcomer, or on a new device | see the group at once | the last checkpoint enough admins have signed, and what came after; the history follows, and says whether the checkpoint was right | it says which admins have not signed |
| A member | keep little on your device | read the history once, keep what it came to and the last hash, and from then on ask only for what is new | the news do not go on from what you have |
| An admin | let others begin early | sign the checkpoint your own device has made, and leave it at the server | it is not of this history, or more admins must sign |

## How it goes

```mermaid
sequenceDiagram
    participant A as Admins
    participant S as Server
    participant N as New device
    A->>A: each makes the checkpoint from the history
    A->>S: sign its hash and its print
    A->>S: leave the checkpoint
    S->>S: is it of this history, and have more signed than not?
    N->>S: ask for the checkpoint and what came after it
    S-->>N: both
    N->>N: show the group, not yet checked
    N->>S: ask for the whole history
    S-->>N: every action since the founding
    N->>N: perform it all, and compare with the checkpoint
    Note over N: keep what it came to, forget the rest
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

## Going on from one's own

A device that keeps its own checkpoint asks nobody to sign it: it is what its own
program came to. It asks the server only for what came after, reads it, makes the
next checkpoint, and forgets what it read. What it comes to is what the whole
history comes to (Lean `KelGroups.Sovereign.Checkpoint`), and so is what it says to a
newcomer of the admins who signed for the keys they were handed: the earlier
signatures are counted with the later ones.

There is no checkpoint just after the members changed, until somebody signs: the
group's next key is made with that action. The device then keeps the one before, and
reads what came after it once more.

What a group has come to can also stay on the disk, and a program look only at the
entries an action is about (Lean `KelGroups.Sovereign.Disk`): the changes of an action
are written together or not at all, and only on the action they were worked out for,
so that two windows on one disk leave a state of the model. No program does it yet.

## A long history in pieces

Who reads a group for the first time has all of its history to check. They can
ask for it some actions at a time: each piece is read, its checkpoint is kept,
the piece is forgotten, and the next one goes on from there. Nothing is taken on
trust. The last piece ends where the group is now, and the same signatures are
checked as when the history is read at once.

A piece alone does not hold the keys that were made after it, and the key of an
action is found from the ones after it. So the server also tells every change of
the group's key: where it is, the locked copies for the reader and what goes
back to the key before. A wrong one is found out, as each key is checked against
the print that the signed action holds.

What only the whole history can say is said at the last piece: whether something
seen before is missing, and what there is to ask about it.

## Who has to sign

An admin signs only a checkpoint that their own program has made from the history.
It is enough when more admins have signed than have not, as for the keys a newcomer
is handed. A silent admin is one who has not signed. Once enough, it stays so.

## What it does not give

- **It does not prove who the admins are.** The checkpoint itself names them, and
  somebody who makes up a whole group makes up its admins too. More admins signing
  than not is enough to show it, not to believe it. The history proves it: performed
  from the founding, it gives the admins even if all of them say otherwise.
- **The history does not prove that it is the latest.** A server can stop at
  yesterday's action, and an admin of long ago can sign another way on from their
  own time. Both are found by comparing the last hash with that of somebody you know.
- A device that has forgotten the history cannot show it to anybody. An admin's
  device keeps it, so that the group can always leave its server.
- It is only as small as what the group has come to. What can be added and never taken
  off is in every checkpoint. What is taken off stays in the history, locked.

## In the model

| What holds | Theorem | File in `lean/KelGroups/Sovereign` |
|---|---|---|
| Who goes on from the checkpoint accepts and refuses what one with the history does | `same_as_with_the_history`, `goes_on_the_same` | `Checkpoint` |
| So does one that has this group alone | `only_the_same` | `Checkpoint` |
| One action, one checkpoint | `one_checkpoint` | `CheckpointCut` |
| Every group can make one, whatever happened in it | `can_be_cut` | `CheckpointAlways` |
| Given with enough signatures, it is the group | `given_is_the_group`, `one_you_trust` | `CheckpointGiven` |
| The members come to the same keys and the same state | `keys_go_on`, `reads_on` | `CheckpointKeys` |
| A piece is read as it is in the whole history | `a_piece_is_read_the_same` | `CheckpointKeys` |
| Who is let in later can open it | `newcomer_opens_it` | `CheckpointKeys` |
