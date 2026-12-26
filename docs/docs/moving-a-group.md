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
| A member | start the group at the new address | hand in a copy that reaches the vote | the copy has a gap, was altered, or does not end up at that address |
| Someone running a server | bring back a group whose server is gone | start it from the last copy somebody has, as a recovery | the group is already being served here |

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

## Going on, or starting again

A copy proves that everything in it is true. It cannot prove that nothing came
after it. So a server tells two requests apart:

- **Going on.** The history in the copy reaches a vote that moves the group to
  this server's own address. The admins wanted the group here, and the server
  they left has stopped. Any member can ask for it.
- **Recovery.** Any other copy: the old server is gone, or it does not let the
  group go. The other server may still be recording, and the two would then be two
  groups with the same beginning. Whoever runs the new server has to ask for it,
  and the members should agree between them first which copy is the latest.

| The copy | Its server | What it can be |
|---|---|---|
| reaches a vote for this address, with this server's key | closed the group | going on |
| reaches a vote for another address | closed the group | a recovery |
| reaches no vote | may still be recording | a recovery |

## What a server checks

- Every history of the copy follows the KERI rules, from its first event on.
- Every action is performed again under the same rules, times included, and the
  application judges its own data again.
- All of it is stored, or nothing.
- A group that is served here is never replaced.
- A group that was here before goes on from what is recorded here: a copy that
  tells it differently is refused.

An identity that somebody put on the new server beforehand, with keys that are not
those of the copy, does not stand in the way: the copy decides.

## Limits

- Somebody with an old copy who runs, or persuades whoever runs, the server at
  the new address can recover the group there first. The start of the real one is
  then refused until that is dropped. Agree with whoever runs the server before
  the vote.
- A server that refuses to let the group go cannot be made to close it. The group
  can leave as a recovery, and its members have to know which of the two they use.
- The address is a host name, with a port when it is not the usual one, in lower
  case. Moving to a server that then changes its name needs another vote or a
  recovery.
- A server does not know its own name when the admins vote, so a group that was
  never moved can be voted to the address it is already at. It closes there like
  for any other address, and any member starts it again there from the copy.
