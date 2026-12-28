# Group rules

## Who this is for

You belong to a kelgroups group, or you build an application on one, and you
want to know who can change the group and what happens when people stop
answering. A group must not stall: if the only admin disappears, or half the
admins do, the people who are still there can carry on, and someone who was
merely away gets a chance to object. That is about one server: a group that
[voted to move](moving-a-group.md) carries on at its new one, and the server it
left takes nothing more from its members.

| You are | You want to | What you do | What you see when it is refused |
|---|---|---|---|
| A member | stay counted | record any action in the group, or a plain sign of presence, within the silence period | a time the server does not accept: sign again |
| An admin | bring someone in | add the identity they made for this group | their member KEL is not hosted or was made for another group, or they are a member already |
| An admin | remove someone, grant or revoke the admin role, change the settings | propose it, then other admins approve | you may not approve your own proposal while another admin is present |
| An admin | take the group to another server | propose its address, then other admins approve | the group is already there; see [Moving a group](moving-a-group.md) |
| An admin, among three or more | remove a fellow admin who does not agree | propose it, then the others approve; the one concerned has no say | their approval is recorded and not counted |
| A member whose admins are all silent | get an admin again | propose electing a present member, then members approve | an admin is present, so there is no election |
| Whoever made a proposal | end it before it takes effect, also when others have approved it | [take it back](#taking-a-proposal-back) | somebody else made it, or it is not open any more |
| An admin who was away | be counted before a decision is made without you | sign before its deadline; it is cancelled if that costs it its majority | after the deadline it has happened |
| Any member | leave | sign a leave | you are the last admin and others remain, or a move of the group has come due |

## Settings

The founder chooses them at creation and they change only by vote. There are
no defaults.

| Setting | Meaning |
|---|---|
| `silence` | seconds a member stays present after their last sign of presence |
| `wait` | seconds a decision waits when it lacks a majority of all admins |
| `threshold` | approvals an application question needs: at least `num/den` of the voters, or more than `num/den` of them |
| `rules` | the version of the application's rules, 1 when not written; a change never lowers it |

`silence` and `wait` must both exceed 300 seconds, the age the server accepts
for a signed time. A threshold must ask for at least one approval and at most
all of them.

## Time

Every action carries the time it was signed, in seconds. The server accepts it
only if it is not before the group's last action, not after the server's clock,
and at most 300 seconds old.

The group is computed only when an action is recorded. Before the action counts,
every silence and every deadline that fell up to its time is applied, in order,
silence first when both fall at once. Nothing is decided while nobody acts.

## Present and silent

A member is present after signing an action, after being added and after being
made admin. More than `silence` seconds later they are silent, until they sign
again. Silent members keep their place and their role. Their approvals are
dropped, and they are not counted among those present. A shorter `silence` can
make members silent as soon as it takes effect; a longer one brings nobody back.

```mermaid
stateDiagram-v2
    direction LR
    [*] --> Present : added by an admin
    Present --> Silent : silence period passes
    Silent --> Present : signs any action
    Present --> Gone : leaves or is removed
    Silent --> Gone : is removed
    Gone --> [*]
```

A member is present or silent, and either can end with them out of the group.

## Changes one person makes alone

| Action | Who | Condition |
|---|---|---|
| add a member | an admin | the identity was made for this group, its KEL is hosted and it is not a member |
| leave | the member | not the last admin while others remain |
| sign of presence | the member | none |

A server that is waiting for a group takes one action more: an admin's word that
the group comes there. It is no proposal, and it takes effect once
[more than half of all the admins](moving-a-group.md#what-the-admins-sign) have
given it.

## Changes that are voted

Removing a member, granting the admin role, revoking it, changing the settings,
[moving the group](moving-a-group.md) to another server and accepting a new key
of the [server](security-design.md#trust) are proposals. An admin proposes and other admins approve. The proposer
approves in a separate action, and only when no other admin is there to do it.
The identifier of a proposal is the digest of the action that opened it.

A majority is half, rounded up: 1 of 1 or 2, 2 of 3 or 4, 3 of 5.

The proposer's own approval does not count toward a majority of all admins,
unless they are the only admin. Toward a majority of those present it counts
only when no other admin is present. So an admin whose one fellow admin is
silent can propose a removal and approve it, and it waits for its deadline: it
does not take effect at once, although one is half of two.

### The admin concerned has no say

When three or more hold the admin role, silent or not, a proposal to remove one
of them, or to end their role, is decided by the others. The admin concerned is
counted neither among the admins the majority is taken from nor among the
approvals, also one they gave before. With two admins nothing changes, or either
could remove the other alone. Removing somebody who is not an admin, elections
and settings are not affected.

| Admins | A removal of one of them needs, besides the proposal |
|---|---|
| 2 | the approval of the admin being removed |
| 3 | the approval of the one other admin |
| 4 | the approvals of both other admins |
| 5 | the approvals of two of the three other admins |

The table is for a proposer who is not the one concerned, with everybody present.
The admin concerned still counts as present: while they are, a proposer cannot
approve alone. So with three admins and one silent, a proposer cannot remove the
other present admin unless the silent one comes back and approves, or the one
concerned falls silent too.

With three or more admins, one who is present alone cannot end their own admin
role by proposal while the others are silent: they wait for one of them, or
leave the group.

### When it takes effect

The admins counted below are those with a say.

- With the approvals of a majority of **all** admins, the change takes effect at
  once.
- With the approvals of a majority of the admins **present**, it waits. The wait
  starts with the action after which they are that majority: an approval, or,
  when silences made them one, the next action recorded in the group. A silence
  alone starts no wait. The deadline is that action's time plus 300 seconds plus
  `wait`.
- The deadline is fixed when the wait starts. If a later action finds that the
  majority of those present is gone, the wait is cancelled.

```mermaid
stateDiagram-v2
    direction TB
    [*] --> Open : proposed
    Open --> Done : majority of all admins
    Open --> Waiting : majority of present admins
    Waiting --> Open : that majority is lost
    Waiting --> Done : deadline passes
    Waiting --> Done : majority of all admins
    Open --> Dropped : proposer loses standing
    Waiting --> Dropped : proposer loses standing
    state "Taken back" as TakenBack
    Open --> TakenBack : proposer takes it back
    Waiting --> TakenBack : proposer takes it back
    Done --> [*]
    Dropped --> [*]
    TakenBack --> [*]
```

A proposal is open, waiting on a deadline, done, dropped or taken back.

### Taking a proposal back

Whoever made a proposal can take it back while it is open or waiting. Nobody
else can, admin or not, and approvals already given do not matter. It holds for
every kind of proposal, elections and moves included.

The proposal ends there and nothing else changes. Taking it back is an action
like any other, so its signer is present again and every other proposal is
judged again. The same change proposed again is another proposal with no
approvals, and an approval of the one taken back is refused. The action stays in
the group's history, signed by whoever took it back.

A waiting decision whose deadline has passed has happened, also when no action
has recorded it yet: it is not there to take back.

A move that is done closes the group on the server it leaves. From the moment a
waiting move comes due that server takes only a sign of presence, which records
it; a leave or any other action is refused, and stays refused until the group is
[started there again](moving-a-group.md).

**An open proposal is judged against the admins the group has at that moment.**
A removal of a plain member that had one approval of five admins has a majority
once only two admins are left, and then takes effect. When three admins become
two, the one concerned has their say again, and an approval they gave before
counts. Waiting or not, a removal of you that is still open can pass.

An approval is dropped when its signer goes silent, leaves, is removed or loses
the admin role, and does not come back with them. A proposal is dropped when its
proposer is no longer an admin. A change that no longer makes sense when it would
take effect, such as removing someone already gone, does nothing.

## When no admin is present

The members present may elect one of themselves. Any member proposes a present
member, members approve, and a majority of the members present starts the wait.
An election always waits. **Any action that any admin records in this group
before the deadline cancels it.** After the deadline it comes too late.

```mermaid
sequenceDiagram
    participant B as Bob, a member
    participant S as Server
    Note over S: Alice, the only admin, has been silent too long
    B->>S: propose electing Bob
    B->>S: approve, as the only member present
    S-->>B: waiting, with a deadline
    B->>S: sign of presence before falling silent
    B->>S: any action after the deadline
    S-->>B: Bob is an admin
    B->>S: propose removing Alice, then approve
    B->>S: sign of presence after the new deadline
    S-->>B: Alice is removed
```

A member who is alone repairs the group like this. They sign often enough to
stay present until each deadline, because a silent proposer's approval is
dropped. This works for a member with no removal of them open.

## Limits

- There is no upper limit on `silence`. A group can vote itself a period of
  years, and then a lost admin is counted for years.
- With two admins who are both present, a removal of one that the other proposes
  takes effect only with the target's own approval.
- With three or more admins, enough of the others remove an admin at once,
  without that admin's consent and without a wait.
- The server's clock decides which signed times are acceptable.
- A removal already waiting stops if its majority is lost, or if its proposer
  stops being an admin, even when the others who approved it are all still there.
  Signing restores you to the count; it does not by itself cancel a removal that
  still has its majority.
- Signing in to read, or replacing a key, is no sign of presence.

## The application

An application keeps its own state beside the group. It is told, in order, every
change to the members: who was added, removed, granted or revoked, who went
silent, who came back and when the settings changed. It cannot refuse any of
those. It judges only the actions that carry its own data, and an action it
refuses is not stored.

In the vote state the library offers to applications (`KelGroups.Vote`), a ballot cast keeps counting when whoever cast it
goes silent. A silent admin who has not voted is not counted in the number a
question needs. A permission asked of one admin waits while that admin is
silent.
