# Security design

This page is for anyone who belongs to a kelgroups group, builds a client or an
application on top of one, or runs the server that hosts it. It answers three
questions before any mechanism is named: what the server can and cannot do to
you, what exactly you sign when you act in a group, and what happens to your
place in the group when a key is stolen or lost.

> **Status.** The design of signing, admission and identity was settled on
> 2026-10-01 and is what the server does, reads for current members only
> included. Who may change a group is described in
> [Group rules](group-rules.md).

## What you get

| You are | You want to | What you get | What you see when it is refused |
|---|---|---|---|
| A member | change the group | an action signed in your own KEL, against the group head you validated; it is final when you see it in the chain | nothing is stored; if the head moved, you re-read it and sign again |
| A member | trust what the server shows | forgery, reordering and a missing interior action are detectable from member signatures alone | a gap in the chain: you refuse to sign until it is resolved |
| A member | read your group | sign a challenge with your current key, then read the group and the histories of those in it | `notSignedIn` with no session; `notAMember` if you are no member, the same whether the group exists |
| A member whose current key is stolen | stop the thief | if you kept your next key apart from the current one, you rotate with it | the thief's actions admitted before your rotation stay in history; a thief who took both keys can rotate too, and only the group can put them out |
| A member who lost both keys | come back | an admin adds your new identity | the old identity is gone; the server cannot recover it |
| An admin | manage who belongs | add members; remove members and grant or revoke admin by majority | a change that would leave members and no admin is refused |
| A member | prove what the server did with an action | an answer signed by the server: the action is the last of the group, at this place, or it is refused on this history | an answer without the signature of the server the group accepted is no answer |
| Someone running a host | run the server | store member KELs and admit actions one at a time | the server has a key to sign its answers, and no say in the group |

## Trust

The server hosts every member's KEL and enforces single-line admission: it
orders group actions by admitting them one at a time. It decides nothing: what
is in a group is what members signed, and the server's signature is no evidence
of that.

A server can still keep something back: an action it was given, or the end of a
history. So it signs what it says, with a key the group accepted when it was
created, and what it signs is evidence of what it did:

| The server signed | What anybody can show with it |
|---|---|
| this action is the last of the group, the third at this time | a history without it at the third place, which the server showed after that time: it kept the action back or has two histories |
| the group has five actions, and this is the last | another answer with another fifth action, or one for a later time with fewer than five: two histories |
| this action is refused, on this history of the group and of its signer | whether the rules refuse it there, by applying them again |

- **Two answers prove something only when they do not go together.** One with
  five actions and a later one with seven may still be of two histories: that is
  seen by looking at the fifth action of the seven.
- **When a history was shown matters.** An older one is shorter without anybody
  having kept anything back, so what proves it is the server's own answer for the
  later time, or its answer to a reading done then.
- **A refusal can also be about the server**: that it does not have the identity
  of somebody to add, or that the group has moved from it. No history shows
  either, so there the answer says what the server claims, and no more.
- **The proof is about the key.** A server started again with its key but less
  than it had recorded, or whose clock went back, gives answers that do not go
  together, whatever the reason was.
- **The key** is in the group's first action, and the server records that action
  only when the key is its own. It changes only when a decision of the admins
  takes effect: with a move to another server, or for the server the group is on.
  An answer counts when it is signed with the key accepted in the history the
  reader has. After a start from a copy that the group did not vote, the key is
  not the accepted one until the admins accept it, and the page says so.
- **A server that does not answer signs nothing**, and no signature proves that.
- The model is in `lean/KelGroups/Sovereign/Answers.lean`.

```mermaid
flowchart LR
    subgraph device["Member device"]
        K["current key<br/>(next key backed up elsewhere)"]
        L["local copy of every group KEL,<br/>validated"]
    end
    subgraph host["Server (decides nothing, signs its answers)"]
        H["hosted member KELs"]
        I["head index<br/>(not evidence)"]
    end
    K -->|"signs group action"| H
    H -->|"admitted or refused,<br/>nothing stored on refusal"| L
    H -->|"KELs and head,<br/>current members only"| L
    I -.->|"may be read,<br/>not evidence"| L
```

What members assume, detect, and leave to the deployment:

| Category | What it covers |
|---|---|
| **Assumed, not detected** | The server may answer nobody, or withhold the latest events from one who asks nobody else. |
| **Detected when members compare** | The server showed two of them different chains (a fork), or fewer actions than it had signed for before: its two signed answers prove it, or one of them with the history of the other. |
| **Detected from member-signed evidence** | Forgery, reordering, and interior omission. |
| **Outside the protocol** | Transport security: see [Rulings after the design](#rulings-after-the-design). |

## The group action

A group action is an interaction event (`ixn`) in the member's own hosted KEL.
The member signs:

| Field | Value |
|---|---|
| group id | the identifier of the founder's identity; none at genesis, where it is the signer's |
| KERI `p` | the digest of the member's previous event in its own KEL |
| time | when the action was signed, in seconds |
| payload | opaque to the core, except the core group actions |
| `prev` | the digest of the last admitted group action, from any member; none at genesis |

`p` and `prev` are two different links. `p` keeps a member's own KEL
hash-chained, as in any KERI KEL. `prev` pins the action to the whole group's
history, and that history crosses member KELs: the group chain is nothing but
the `prev` links inside admitted actions.

```mermaid
flowchart RL
    GID(["group id"])
    subgraph alice["Alice's KEL (creator)"]
        direction RL
        A0["icp"]
        A1["ixn: genesis<br/>prev = none"]
        A2["ixn: add Bob"]
        A3["ixn: action"]
    end
    subgraph bob["Bob's KEL"]
        direction RL
        B0["icp<br/>(hosted before Bob is added)"]
        B1["ixn: action"]
        B2["rot<br/>(no group position)"]
        B3["ixn: action"]
    end
    A1 -->|"p"| A0
    A2 -->|"p"| A1
    A3 -->|"p"| A2
    B1 -->|"p"| B0
    B2 -->|"p"| B1
    B3 -->|"p"| B2
    A2 ==>|"prev"| A1
    B1 ==>|"prev"| A2
    A3 ==>|"prev"| B1
    B3 ==>|"prev"| A3
    GID -.->|"SAID of"| A0
```

Thin arrows are KERI `p` links, each inside one KEL. Thick arrows are group
`prev` links, which cross from one member's KEL to another's. The genesis action
is the creator's first group action; its `prev` is none and the group id is the
creator's identifier. Bob's rotation sits in his KEL between two of his
actions, but no `prev` points at it: rotations have no place in the group chain.

## Admission and retry

The server admits a group action if and only if:

- the signature is valid;
- `p` is the member's KEL tip;
- `prev` is the current group head;
- the signed time is not before the group's last action, not ahead of the
  server's clock and at most 300 seconds old;
- the signer is a member once what was due by that time has happened, or the
  action is the genesis;
- the [group rules](group-rules.md) allow the action, and the application does
  not refuse its own data.

Admission appends the action to the member's KEL and advances the group head
in one atomic step. Otherwise nothing is stored. A refused event is void, so
signing again at the same KEL sequence number is not duplicity.

```mermaid
sequenceDiagram
    participant M as Member
    participant S as Server
    M->>M: validate every group KEL locally
    M->>S: ixn signed with p = own tip, prev = group head
    alt every admission condition holds
        S->>S: append to member KEL and advance head, atomically
        S-->>M: admitted
    else any condition fails
        S-->>M: refused, nothing stored
        M->>M: if the head moved, re-read it, re-validate, sign again
        M->>M: if an own rotation was admitted meanwhile, sign again with p = the new tip
    end
    Note over M,S: a lost response is retried with identical bytes
    M->>S: same ixn bytes again
    S-->>M: lands at most once, because prev already pins its position
    M->>M: treat own ixn as KEL history only once seen admitted
```

- **Retry.** After a lost response the member resends the identical bytes. The
  action lands at most once.
- **Finality.** An action is final when it is visible in the chain.
- **Own history.** A member treats its own `ixn` as part of its KEL history only
  after it has seen that event admitted.

## Group chain and replay

The chain is the `prev` links inside admitted actions. No server-side structure
is evidence: a head index the server keeps is a convenience, never proof.

Each member holds and validates every group KEL locally before signing. Every
`prev` must resolve locally, link by link, back to the genesis action; if one
does not, the member has found a gap and refuses to sign.

```mermaid
flowchart TD
    S["fetch every group KEL"] -->|"local copy"| V{"every KEL valid?"}
    V -->|"no"| R["refuse to sign"]
    V -->|"yes"| W{"every prev resolves<br/>back to genesis?"}
    W -->|"no: gap found"| R
    W -->|"yes"| G["sign against the validated head"]
```

## Identity

- **Rotations live only in member KELs.** The server admits a rotation on KERI
  validity alone, unless the identity's group has moved to another server, the
  identity was never in a group and the server has no room for the rotation or has
  kept it waiting too long, or it was removed from the group and has added all it
  may; it has no position in the group chain. An action signed before
  a rotation and still in flight is stale, because its `p` is no longer the
  member's tip: it is refused, and the member signs it again.
- **Pre-rotation is mandatory.** Every inception and rotation commits to the
  digest of the next key.
- **The ML-KEM key goes with the signing key.** Both are made from one secret, and
  every inception and rotation writes the public one: the member keeps one secret
  as before.
- **Split custody.** The current key lives on the device; the next key is backed
  up separately.
- **Stolen current key.** The member rotates with the next key. Actions admitted
  before the rotation stay in history; there is no undo and no rollback.
- **Both keys lost.** The identity is lost. The member creates a new identity
  made for the group and an admin adds it. The server has no recovery power.

```mermaid
stateDiagram-v2
    [*] --> Active : inception, next key committed
    Active --> Active : rotation with the next key, admitted on KERI validity
    Active --> Compromised : current key stolen
    Compromised --> Active : rotate with the backed-up next key, actions admitted before stay
    Active --> Lost : current and next key both lost
    Lost --> [*] : no server recovery, an admin adds a new identity
```

### One identity, one group

A person has a separate identity in each group. The inception of an identity
says what it is for, in one anchor and nothing else:

| The anchor | The identity |
|---|---|
| `{"t": "found"}` | founds a group, whose identifier is its own |
| `{"t": "join", "group": <id>}` | takes part in the group named |

Either may also hold `"introduction": <digest>`, and both hold the member's ML-KEM public key,
behind which a [locked group](locked-groups.md#two-locks) puts their copy of its key. The server,
whoever replays a history and the browser refuse any other inception (`noGroupNamed`, or
`noQuantumKey` for the key).

An identity made for one group is refused in every other (`madeForAnotherGroup`):
the add is judged on the inception alone, so it fails before the identity has
done anything, after it has left, and on any server that hosts it. A founder's
identity is added to no other group, and an identity made to join founds nothing
(`notAFounder`). So one identity founds one group; whoever founds again makes a
new one.

**Introductions.** Somebody who asks to join may show who they are with an
introduction: a statement, signed with an identity the group's admin already
knows, that names the new group and the keys the new identity starts with and
holds a random value. It cannot name the new identifier, which is computed from
the inception that holds its digest. The protocol sees only that digest. Making
the statement, checking it and showing it later are the application's; the
group's rules do not judge it. The digest says which introduction the identity
was made with, so which one an admin accepted by adding it. Alone it does not
show that the introduction was valid. An identity cannot get another one later:
a new identity is made.

## Membership

Membership is the meaning the core gives to its own payloads; application data
is opaque to it. The rules are in [Group rules](group-rules.md). In short:

- the creator is the initial sole admin;
- an admin adds a member alone, and a member leaves alone;
- removing a member, granting or revoking admin, changing the settings,
  accepting a new key of the server and moving the group to another server are
  decided by a majority of admins, or of the admins present after a wait; among
  three or more admins, the one concerned by a removal does not vote on it;
- with no admin present, the members present can elect one;
- a group with members always has an admin;
- a new member's identity was made for this group, and its KEL is hosted before
  the action that adds it;
- a removed member's past actions stay valid; its later ones are refused.

```mermaid
stateDiagram-v2
    [*] --> Hosted : identity made for the group, its KEL hosted
    Hosted --> InGroup : an admin adds it
    note right of Hosted : the creator enters by its genesis action, as the sole admin
    state InGroup {
        [*] --> Member
        Member --> Admin : granted or elected
        Admin --> Member : revoked
    }
    InGroup --> Removed : removal decided, past actions stay valid
    InGroup --> Left : its own leave action
    Removed --> [*]
    Left --> [*]
```

## Rulings after the design

Two rulings were settled after the design above and have the same standing.

- **Reads are for current members only.** A group's KELs and head may be read
  only by its current members. A reader proves control of a current member key
  by signing a challenge the server issues.
- **TLS is required at deployment.** It sits outside the protocol and keeps
  reads and sessions private; integrity does not depend on it but rests on
  member signatures.

## Who reads what

A current member is somebody the group has as a member as of its last recorded
action; a silent member is one. Adding somebody lets them read from that action
on, and removing them, or their leaving, stops them from that action on.

| Who asks | What they may read | Otherwise |
|---|---|---|
| anybody | the client's own pages | |
| an identity, in any group or none | its own history, whole | `notYourHistory`, the same whether that identity is hosted or not |
| a current member of a group | the group, its head, and the whole history of every identity that is or was in it, key replacements made after leaving included | `notAMember`, the same whether the group exists or not; an identity never in the group is `notInThisGroup`, the same whether it is hosted or not |
| a current admin of a group | also the history of an identity made to join it and not let in yet: who adds them needs their key | as above |
| anybody else | nothing of a group | `notSignedIn` without a session, `notAMember` with one |

An action submitted by somebody who is no member is answered `notAMember`
whether the group exists or not, too. Hosting an identity, asking for a
challenge and signing in are open to anybody.

An admin reads nothing of somebody before adding them: adding needs only that
their identity is made for this group and hosted here.

**Leaving.** Once your leave is admitted you can no longer read the group, but
you can always read your own history. So a client takes the server's admission
for a yes, and after anything else, a refusal included, looks there: the leave
is in it, you have left; it is not, you have not; it cannot be read, the client
says it does not know. Then it lets the group go.

### What a fellow member can see of you

Fellow members read your whole history. A history is one line of everything
that identity did on the server, and an identity takes part in one group, so
they see what you did in this group and nothing of what you do in another.

What the members of two groups, or the server, can tell about one person:

- **The protocol links nothing.** Your identities have different identifiers
  and nothing in one history names another. An introduction names the group it
  is for and the new keys, and holds a random value, so its digest differs from
  group to group and cannot be guessed. Somebody who is in both of your groups,
  or runs the server, finds no match between the digests.
- **Other things can.** The names people give each other, a key used by two
  identities (a program has to give each its own), and what a server or a
  network records about connections and their times can all give it away.
- **A match proves nothing.** Anybody can put a digest they have seen into an
  inception of their own.

The members of a group you left, or were removed from, keep seeing your history
in it as long as they are members, later entries included: your key
replacements among them.

### What the server reads

In a group without a key the server reads everything its members do. In a group that has one it reads who
is a member, who signed and when, and nothing of what the application is given:
[Groups only their members can read](locked-groups.md). Breaking one of X25519 and
ML-KEM-768 alone does not change that. Signatures are not covered: a large quantum
computer would forge them.

## Signing in to read

```mermaid
sequenceDiagram
    participant M as Member
    participant S as Server
    M->>S: ask for a challenge
    S-->>M: a random challenge, good once and for one minute
    M->>S: signature over purpose, host name, identifier and challenge
    S->>S: check the name is its own and the key is current
    S-->>M: a session, for at most one hour
    M->>S: read, with the session in a header
    S->>S: same keys as at sign-in, and still a member?
    S-->>M: the group, or a history
```

The reader signs four lines joined by line feeds, and builds them itself; it
never signs bytes the server sends:

```text
kelgroups read
<host name the request is sent to, with its port when it has one, in lower case>
<the reader's identifier>
<the challenge>
```

| Rule | Why |
|---|---|
| The first line states the purpose | a signature made to read is never an event of a KEL, nor anything else a member signs |
| The host name is the one in the address the reader opened, with its port | a server cannot take a challenge from another server and have the answer open that one; two services on one name are two services |
| The server accepts only the names it was told are its own (`wrongServerName` otherwise) | a proof made for another server opens nothing here |
| One current key signs, whatever threshold the identity needs for its events | reading changes nothing |
| A challenge is used up by the first proof that is good, and expires after one minute | a proof cannot be used twice |
| A challenge states its own end, under a code only this server can make, and the server keeps none that is waiting | however many a stranger asks for, nobody else's is lost |
| A session is a random value kept in the server's memory, sent as `Authorization: Bearer`, never a cookie | no other site can make your browser send it, and restarting the server ends every session |
| A session ends after one hour, however much it is used | |
| Every read checks again that the keys are those of the sign-in and that the reader is still a member, against the same state it answers from | a removal or a key replacement ends the reading at once |
| Read answers are marked `Cache-Control: no-store` | no cache answers in place of the check |

Anything wrong with a proof gets one answer, `notProven`. A session that is
unknown, over, or made with keys since replaced gets `notSignedIn`: sign in
again.

**Limits.** The server keeps at most 4096 sessions of members of its groups and
1024 of everybody else, 16 of one identity, and drops the oldest to make room.
Strangers can only push out strangers. Whoever can add members to a group can
add enough of them to make the others sign in again; on a server where anybody
can create a group, that is anybody. Who is added to a group after signing in
counts as a stranger until they sign in again. A challenge holds for the server
that made it until it starts again.

Anybody can make identities, and a server keeps them before anybody adds them to
a group. It keeps at most 200 events of identities that wait to be added to one
group, and 2000 of all others that are in none. A new identity that finds the room
full takes the place of the one that has waited there longest, whose history is
deleted; whoever holds that first event, the identity itself or the admin it asked,
can send it again. A rotation that finds no room is answered `tooManyWaiting`.
Those who have waited for more than 30 days count as gone when the next identity
event is decided, their own rotation included (`unhosted`), and are deleted when
one is accepted. Who is or was in a group is never counted among them nor
forgotten. Those who came before their group was founded count among its 200 from
then on. A copy of a group brings only who is or was in it. Somebody who keeps
filling the room of a group can push a newcomer out before the admin adds them;
the admin's program then sends the newcomer's first event again. Its members
notice nothing.

One who was removed from a group can still rotate their own keys: the server
takes 100 more events from them and then answers `tooManyAfterRemoval`, until
they are added again. A member's history is not limited.

**What this does not protect.** Signing in hides nothing from whoever runs the
server ([What the server reads](#what-the-server-reads)). Whatever a member has
read, they keep. Without TLS, a session can be taken from the line and used
until it ends.

## Out of scope

- **Multi-signature (k-of-n) actions.**
- **Application rules**, such as those of
  [Reactivegas](https://github.com/paolino/reactivegas): they are built on this
  library, outside this repository.

## Decisions

| Decision | Chosen | Over | Why |
|---|---|---|---|
| What `prev` covers | the whole group head | a per-resource state | any two concurrent actions conflict; the one refused re-reads the head and signs again, so the group has one line of history |
| How `prev` refers to an action | a digest only | a member, KEL position and digest triple | every member holds the full validated KEL set, so the lookup is local |
| Forks and withheld events | the server signs what it says, with a key the group accepts | only written trust assumptions | without it, "I sent it and it was not recorded" is one person's word; with it, a member shows the server's own signature |
| Where membership lives | in the core | left to applications | the server admits, and replay counts, only actions from current members |
| What silent admins block | decided by those present after a wait | a majority of all admins only | a group whose admins are gone must be able to carry on, and an admin who was only away must be able to object |
| When time takes effect | when the next action is recorded | a server timer that writes outcomes | the server's signature is no evidence of what is in a group, so every outcome is replayed from member signatures and their times |
| Moving to another server | voted by the admins, and signed in the history | copying the files out of band | without a vote in the history nobody can tell the group that moved from a copy somebody started, and both would go on; see [Moving a group](moving-a-group.md) |
| Who judges what is locked | every member's program, and what is wrong counts for nothing | the server, or stopping at the first wrong action | the server cannot read it, and no member may be able to stop the others |
| Copies of a group's key | made by a fixed recipe from the key alone | ordinary encryption with something random in each copy | every member can make all the copies again and see that each is right |
| Identity across groups | a separate identity in each group | one identity for all of a person's groups | members read a whole history, so it holds one group only; a group moves with everything about its identities, and a replaced key has one history to reach |

## Open

These are not decided and nothing on this page should be read as deciding them.

- **Comparing what the server said**: how members pass its signed answers to
  each other.
- **An action carried by another**: how one that a member has signed, and an
  admin delivers later, finds its place after others have been signed.
