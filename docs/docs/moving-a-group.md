# Moving a group to another server

A group lives on one server at a time. This page is for its members, who may
want to leave a server, for its admins, who decide it, and for whoever runs the
server it leaves or the one it goes to.

## What you get

| You are | You want to | What you get | What you see when it is refused |
|---|---|---|---|
| A member | keep a copy | the whole history of the group in one file, to be checked by anybody | nothing: every member may, also after the group has moved |
| An admin | move the group | propose the new address; when enough admins approve, the group closes here and goes on there | the address is not written as a server's name, or it is the one the admins last moved the group to |
| A member of a moved group | go on | this server names the new address; there, the same identity, group and history | the group was not started at the new address yet |
| A member | start the group at the new address | hand in a copy that reaches the vote | the copy has a gap, or was altered |
| A member | take the group away from a server that does not help | hand a copy to another server, which waits for the admins | the server serves the group already, or an admin has signed for another copy |
| An admin | bring the group to that server | sign that it comes there; it is there once more than half of all the admins in the copy have | you have signed it already |
| Someone running a server | bring back a group whose admins cannot | start it from the last copy somebody has, as a recovery | the copy lacks actions that this server holds |

## How it goes

```mermaid
sequenceDiagram
    participant A as Admins
    participant O as Server it leaves
    participant N as Server it goes to
    A->>O: move the group to the new address, proposed and approved
    O->>O: record the vote, then close the group
    A->>O: any new action
    O-->>A: refused, with the new address
    A->>O: download the copy
    O-->>A: every history of the group
    A->>N: start the group from the copy
    N->>N: check every signature and perform every action again
    N->>N: does the history end up at my address?
    N-->>A: the same group goes on here
```

The vote is one like the others in [Group rules](group-rules.md): a majority of
all admins closes the group at once, while a decision that passes only because
somebody is silent waits, and the silent one can still object. When its time
comes, this server takes only a sign of presence: the first one records the move,
and a leave or any other action is refused. After that no action of the group is
recorded here. A new identity naming the group can still be hosted; it adds
nobody.

**The key of the new server is in the vote.** A server signs what it answers, and the group
says which key it accepts. Read the key at `https://<new address>/server`, or have it from
whoever runs that server, and propose the move with it. If the server there has another key when
the group arrives, it does not take the group. After a recovery the group still accepts the old
server's key: an admin proposes the new one, and once it is accepted the answers of the new
server count.

A closed group stays readable where it was, for its members, for as long as that
server runs.

## Going on, waiting, or starting again

A copy proves that everything in it is true. It cannot prove that nothing came
after it. So a server tells three things apart:

- **Going on.** The history in the copy reaches a vote that moves the group to
  this server's own address. The admins wanted the group here, and the server
  they left has stopped. Any member can ask for it.
- **Waiting.** Any other copy a member hands in: the server keeps it and waits
  for the admins to [say that the group comes](#leaving-a-server-that-does-not-help).
- **Recovery.** Whoever runs the new server starts it from a copy without the
  admins. The other server may still be recording, and the two would then be two
  groups with the same beginning, so the members should agree between them first
  which copy is the latest.

| The copy | Its server | What handing it in leads to |
|---|---|---|
| reaches a vote for this address, with this server's key | closed the group | the group is served |
| reaches a vote for another address | closed the group | the server waits |
| reaches no vote | may still be recording | the server waits |

## When a server breaks down

A server put back from a backup holds fewer actions than were signed. What to do depends on
whether anybody has signed on it since.

- **Nobody has.** The history is only shorter. Whoever runs the server gives it a copy that has
  the lost actions. A copy that lacks an action the server holds is refused, so nothing goes.
- **Somebody has.** There are now two histories, both signed, and nothing joins them. The admins
  choose one. Whoever runs the server starts the group over from it, and keeps what was there.
  The group waits until more than half of its admins have signed that it comes, even where it was
  at this address before.

A member's device that had read an action of the other history does not go back by itself, and no
server can take it back. It asks its owner only when more than half of the admins **that device
knew** stand by the start over: they signed that the group comes, or have signed after it. The
admins listed in the history shown do not count for this: one admin, with a server that passes on
nothing of the others, could write a history where the others fell silent and were removed.

What was signed only on the history given up is not carried over. Whoever signed it signs it again.

If the admins have changed so much on the history given up that half of those a device knew never
sign on the other, that device does not go back.

## What a server checks

- Every history of the copy follows the KERI rules, from its first event on. A
  [checkpoint](checkpoints.md) does not do in its place.
- Every action is performed again under the same rules, times included, and the
  application judges its own data again.
- All of it is stored, or nothing.
- A group that is served here is never replaced by what somebody hands in. Whoever runs the
  server can give it back lost actions, or start it over.
- A group that was here before goes on from what is recorded here: a copy that
  tells it differently is refused.
- After a group has left, the server takes only a copy that has every action it
  recorded of the group.

An identity that somebody put on the new server beforehand, with keys that are not
those of the copy, does not stand in the way: the copy decides.

## Limits

- Somebody with an old copy, or with one that parts from yours, can hand it to a
  server first. A longer copy takes its place only while no admin has signed
  there, and only if it goes on from that one. Whoever finds another copy there
  uses a server that does not hold the group. Whoever runs a server can also
  recover the group there from an old copy, and the start of the real one is then
  refused until that is dropped. Agree with whoever runs the server before the
  vote.
- A server the group has left takes only a copy that has every action it
  recorded of the group, and goes on saying where the group went while it waits
  for it. This does not hold against somebody who adds to all of it: see
  [What no rule can prevent](#what-no-rule-can-prevent).
- A server that refuses to let the group go cannot be made to close it. The group
  can leave as a recovery, and its members have to know which of the two they use.
- The address is a host name, with a port when it is not the usual one, in lower
  case. Moving to a server that then changes its name needs another vote or a
  recovery.
- A server does not know its own name when the admins vote, so a group that was
  never moved can be voted to the address it is already at. It closes there like
  for any other address, and any member starts it again there from the copy.

## Leaving a server that does not help

An admin whose server is gone, does not answer, or does not take the vote to
move, gets the group to another server by what the admins themselves sign. What
those signatures prove, and what they do not, is under
[What no rule can prevent](#what-no-rule-can-prevent).

### Going on, or waiting

A server given a copy does one of two things. What counts is where the history
in the copy puts the group, however it got there: by a vote to move, or because
enough admins had already signed that it comes.

| Where the history in the copy puts the group | The new server |
|---|---|
| at this address, with this server's key | serves the group at once |
| at another address, or here with another key | waits for the admins |
| nowhere: the group never moved | waits for the admins |

### What the admins sign

A member hands a copy to another server, and the admins sign, each for
themselves, **the group comes to this address, with a server of this key**. It
is not a proposal and nobody votes on it. Only a server waiting for the group
takes it: a server that serves the group refuses, and there the admins move it
by their vote.

```mermaid
sequenceDiagram
    participant M as A member
    participant N as Server it goes to
    participant A as Admins
    M->>N: a copy of the group
    N->>N: check every signature and perform every action again
    A->>N: the group comes here
    Note over N: half of the admins or fewer: nothing changes, it waits
    A->>N: the group comes here
    Note over N: more than half of all the admins: the group is here
    N-->>M: the same group goes on
```

**More than half of all the admins of the copy that was given**, silent or not:
with two admins both, with three two, with four three. Half is not enough: in a
copy with two admins, both have to sign.

While it waits, the server takes of the group nothing but those signatures, or a
longer copy given to it, and besides them the members' changes of their own
keys, which somebody may need before they can sign. Time does not run for the
group: nobody goes silent and no wait ends because of a signature that the group
comes. Neither this nor what is said below about the arrival is about the
application's money, which the group rules do not hold.

### A longer copy

The copy given first may not be the last one there was. **As long as no admin
has signed**, a longer copy that goes on from the first can be given to the
waiting server, and it ends as if that one had been given first. A copy that
parts from the first is refused: the server answers that the histories diverge.
**After the first signature no other copy is taken**: the server answers that
this group already has signatures to come here, and nothing changes.

So give the longest copy the admins have before anybody signs. What was done on
the old server after that copy is done again on the new one. If the copy was the
wrong one, the right one goes to another server, one that does not hold the
group: the signatures given to the first server do not count there.

Anna, Bruno and Elena are admins. A member gives a new server a copy taken
before Anna removed Bruno and Elena, and finds the newer one afterwards:

- if nobody has signed yet, they give the newer copy. Anna is its only admin, so
  Anna's signature alone brings the group, and Bruno and Elena are not asked;
- if Bruno has signed, the newer copy is refused. The member takes it to another
  server, where Bruno's signature does not count.

A change of key made at the waiting server stays when a longer copy is given,
also at a server the group had left. One case does not work: when that member
also signed something on another server that had the group, with the key they
had there. The copy from that server then parts from what is recorded here and
is refused (`diverges`), so it has to go to a server that does not hold the
group. On the way back to a server the group had left, this is found only after
the vote has closed the other one: a member does not change their key on a
server the group has left.

### When the group arrives

- the group is at the new address, with the new server's key; the open proposals
  about moving or about the server's key are dropped;
- the other proposals keep their proposer, their change and the yes already
  given;
- every member counts as heard at that moment, so nobody is silent: a time with
  no server is nobody's silence;
- none of them has a deadline: with everybody heard, a proposal needs the same
  approvals as if nobody had ever been silent. A wait begins again only when
  somebody is silent again. Nothing takes effect because of the time spent
  waiting. An election of a new admin is cancelled, as when a silent admin
  signs;
- members, admins and rules are what they were.

An admin who is gone for good is silent again one silence period later, so the
group does not stop for them.

### What no rule can prevent

A server that does not help cannot be made to close a group, and nobody outside
it knows what it recorded last. So these stay possible.

**The count is of the admins in the copy that is given, at the times written in
it.** Nobody vouches for those times once the server that recorded them is not
asked. So one admin can prepare at home a copy in which the others are silent and
then removed, or cut one at the founding, when they were alone, and bring a group
with the same identifier to a server. There they are its only admin, and their
signature, or a vote to move written into that copy, is enough.

The server the group left is no exception. Somebody can add to everything it
recorded, remove the others there, and vote the group back to it: it then serves
that history and no longer says where the group went.

What cannot be done: nobody else's signature can be made, and nothing you hold
can be taken from you. What protects you is your own copy. It shows a prepared
one when it has something recorded after the point where the other was cut: the
two part, or the other stops short of yours. A prepared copy that contains all of
yours is not told apart by that. So keep your copy recent, and before you follow
anybody to a new address, compare what it holds with your copy: it has to contain
all of yours, and you look at who the admins are there and here, and since when.

**Admins removed while they were silent can take the group back from an older
copy.** Anna, Bruno and Elena are admins. Bruno and Elena go silent, and Anna
removes them both, after the wait. Bruno and Elena give a new server the copy
that ends before the removals, and sign that the group comes there: two of the
three admins of that copy. They signed nothing in between, so nothing
contradicts them, and somebody who never saw the removals cannot tell. A member
who saw them keeps the longer history, and their program does not take the
shorter one for it: it says that the two part.

**The group can be in two places with nothing to show who is at fault**, when
most admins are silent. Five admins, three silent: Alice proposes to move, Bob
says yes, and among those present that is enough after the wait. The three
others, from the copy that ends before the proposal, say the group comes
somewhere else: more than half of five. No admin signed both. The same holds
when an admin did sign both, if their yes was before the point where the copy
ends, or if they changed their key in between. An admin who signs two places
after the same event of their own history does leave a proof, two different
actions in the same place of it.

In every case, what a member has is their own copy. Agree between you which
server you use.

Where the admins cannot sign, because too few of them are left, the way out is
the recovery described above. `kelgroups-server` has no command to ask for one:
whoever runs the new server needs a program built on the library.
