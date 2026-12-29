# Groups only their members can read

A group can keep what its members write from everybody else, the server
included. This page is for its members, for whoever runs the server, and for
whoever builds an application on the library.

A copy of the key is behind two locks, so that whoever records a group today cannot read it later by
breaking one of them.

## What you get

| You are | You want to | What you get | What you see when it goes wrong |
|---|---|---|---|
| A member | write something for the others alone | only the members of that moment can read it | an action that breaks the application's rules is not signed, and you are told why |
| A new member | know how things stand | the whole history, from the first action, from the moment you are let in | the copy of the key made for you is wrong: you read nothing until the next action of somebody else |
| Somebody who left or was removed | | what you could read before; nothing written after | the group is not readable by you |
| Whoever runs the server | keep a group without reading it | who signed, when, who is a member, how big things are | a refusal, by its name, for a key that is missing or not for the right people |
| Everybody | the same accounts as the others | every member's program computes them alone, from the same history | an action that does not count is shown as such, to everybody alike |

What the server and whoever carries the messages still see: the members and their public keys,
who does what and when to the membership, how many actions there are, and roughly how long each is.

## How the key goes round

```mermaid
sequenceDiagram
    participant A as Anna, admin
    participant S as Server
    participant B as Bruno, new
    A->>A: a new key of the group, at random
    A->>S: "Bruno is a member", with the key locked for Anna, the key locked for Bruno and the key before
    S->>S: one copy for each member, and for nobody else?
    B->>S: the history, please
    S-->>B: every action, still locked
    B->>B: opens his copy, then the key before it, and so on to the first action
    B->>B: makes Anna's copy again: is it the one she got?
```

The key is in the history. A new one comes with the first action after the readers changed: somebody
came, left, was removed, or replaced their own key. Whoever signs that action brings it, whatever the
action is. Nothing already written is locked again: each key opens the one before it, so a new member
goes back to the start, and somebody who left has no way forward.

**Nobody has to be believed.** The copies are made from the group's key by a fixed recipe with nothing
random in it, so a member who opens their own copy can make all the others and compare. One copy that
is not right, and the new key counts for nobody; the group goes on with the key before, and the
next honest action brings another. The server cannot make this check, because it has no key: it only asks that
there is one copy for each member, for the key they sign with now.

## Two locks

Each copy is locked with X25519, which a large quantum computer would break, and with ML-KEM-768, the
[FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) standard made to withstand one. It opens only with
both secrets. Breaking either one alone gives no key: not to the server, not to whoever got a backup, and
not to somebody gone who kept everything. A copy opens only where and for whom it was made: the group,
the point of its history and the member's identifier enter the key that locks it.

| What | Where it is | Size |
|---|---|---|
| A member's ML-KEM public key | written, signed, in the event that makes the identity and in every one that replaces its key | 1184 bytes |
| One copy of the group's key | in the history, one for each member at every change of key | 1168 bytes, where one lock would take 80 |

A member keeps nothing more than before: the ML-KEM key is made from the same secret as the key they
sign with, by a recipe of its own, so neither secret is made from the other.

The recipe has a name and a number, `x25519-ml-kem-768` and 1, written with every change of key. A program
that meets another one stops and says so, and the server takes no change of key made by another one.

## What the second lock costs

One change of key adds about 1.7 kB of history for each member: 34 kB in a group of 20, 100 kB in a
group of 60, where one lock would take 4.5 kB and 14 kB.

A member who opens a group makes again every copy of every key it ever had. These are the times of the
recipe alone, without the rest of reading a history, in the program compiled to WebAssembly and run in
Chromium on a desktop processor slowed six times, to stand for a phone:

| Group | One change of key | Opening after 20 changes of key | 20 own copies opened |
|---|---|---|---|
| 20 members | 0.14 s | 1.8 s | 0.34 s |
| 60 members | 0.26 s | 5.1 s | 0.35 s |

## What a member has to know

**Nobody keeps to what they were told first.** Whoever lets somebody in could give them a key that leaves out the
last ones. So a member's program gathers every key it can find, from each copy made for it back to the first key, and
judges the whole history again with them. The next right change of key, by anybody, brings a newcomer who
was told wrong to the same accounts as the others.

**A member whose public key is not one** can hold nothing. An ML-KEM public key that is not a key by the
check of the standard is refused when it is written, in the event that makes the identity and in one that
replaces its key. A signing key that cannot be agreed with by X25519 gets a copy that opens nothing: never
one behind a single lock. An honest program does not let such a member in, and if a dishonest one does, the
others go on and can remove them.

**A wrong action stops nobody.** The server cannot judge what it cannot read. An action that does not
open, that breaks the application's rules, or whose signer saw other accounts, stays in the
history and counts for nothing. Every member's program finds this by itself, and finds the same.

**The application's rules have a version.** It is one of the group's settings, so a change of rules is voted like
the others and holds from a precise action on. It never goes back. A program that has not
that version yet stops and says so, instead of showing accounts that others do not have. So a version that nobody
has would close a group for good: a server takes no action that asks for a version it has not, and no program
signs one that asks for a version it has not (`withRules`, `asksForRules`).

## Who signs for a newcomer's keys

One admin lets somebody in, without a vote, and their program makes the newcomer's copy of the key. The newcomer's
program makes everybody's copies again, so it sees whether all were given the same key. It cannot see alone
whether the link to the key before leaves one out.

**More than half of the admins sign for it, and nobody has to do anything more for that.** What an admin does next, a
vote or a sign of presence, is locked with the key they have, says what accounts they saw, and is signed. If it
opens for the newcomer and says the accounts the newcomer has, that admin signed for both. An admin whose program
found the key wrong brings a right one with the same action.

`readCountersigned` says who let the reader in, which admins have signed since, which have not, and whether it is
enough:

- the admins counted are those there are, and those who signed as admins and are admins no more;
- a silent admin is one who has not signed;
- the reader's own word does not count, and that of whoever let them in does: in a group with one admin, that
  admin is the majority;
- enough once is enough: with the right keys at one moment, nothing written later takes them away.

A newcomer is held back in nothing meanwhile. The words of admins that no longer agree, once a right key has come, are
not counted. What it takes is that at most half of the admins would sign for what is false.

This cannot tell a group from an invented one, which has invented admins: whoever joins needs the identifier of the
real group from somebody they trust.

## What is not claimed

- **Who may write is not covered.** The two locks guard what is read. Signatures are Ed25519, which a large
  quantum computer would forge: who has one can sign as any member from then on.
- **Both locks broken opens everything.** Whoever records a history now and later breaks both X25519 and
  ML-KEM-768 reads all of it, back to the first action.
- Somebody who could read can tell others, or keep their key. What was written while they were a member stays readable to them.
- Whoever gets a member's key reads what that member reads, back to the first action. Replacing the key keeps
  them out of what is written from the next action on.
- A new member checks the history against the rules, not against the other members' word: until others have acted
  after they came in, what they see was handed to them by one person (see
  [who signs for the keys](#who-signs-for-a-newcomers-keys)). The next action of somebody honest puts it right; what the
  newcomer wrote before that may then count for nothing.

## The wire form

A group has a key if its first action brings one. Two fields can be beside the payload of a
[group action](implementation.md#group-actions). Bytes are in base64url without padding.

```json
{"group": "<group id>", "payload": {"t": "present"}, "prev": "<head digest>", "time": 1800000000,
 "key": {"print": "<32 bytes>",
         "recipe": {"name": "x25519-ml-kem-768", "number": 1},
         "copies": [{"for": "<member>", "with": "<their public key>", "copy": "<1168 bytes>"}],
         "back": {"at": "<digest of the action that brought the key before>", "key": "<48 bytes>"}},
 "locked": "<bytes>"}
```

`with` is the member's signing key; the ML-KEM key is the one written with it in their history.
`copies` are in the order of the members' identifiers, each once. `back` is `null` in the first action.
Opened, `locked` is `{"seen": <fingerprint of the accounts before this action>, "what": <data for the application, or null>}`.
Data for the application is never in the payload of such a group: an action that has some and nothing else is
`{"t": "present"}`.

| Refusal | Status | `error` |
|---|---|---|
| a key or something locked, in a group whose first action brought no key | 422 | `notLocked` |
| data for the application that everybody could read | 422 | `inClear` |
| the readers have changed and the action brings no key | 409 | `keyNeeded` |
| the copies are not one for each reader, for the key they sign with | 409 | `keyNotForThem` |
| the copies are made by a recipe this server does not know | 422 | `unknownRecipe` |
| an older version of the application's rules is proposed | 409 | `olderRules` |
| a version of the application's rules that the server has not is asked for, by founding the group with it, proposing it or approving it; the detail is the version | 409 | `rulesNotHere` |

On replay, which cannot know when a member replaced their key, a copy may be for any key that was theirs.

The recipe, and why it has nothing random in it, is explained in `KelGroups.Locked`;
`KelGroups.Client.Locked` makes the same bytes in the browser. The values of `test/vectors` are checked by
both: the published values of FIPS 203, and whole copies.

The command line takes ML-KEM from [`mlkem`](https://hackage.haskell.org/package/mlkem), the browser from
[`@noble/post-quantum`](https://github.com/paulmillr/noble-post-quantum), at one version held with its
hash. Like `tweetnacl`, it sees the members' secrets.

## For an application

```haskell
readChain :: Program s -> Reader -> Map Text MemberKel -> Set Text -> Chain -> Either Stopped (Reading s)
write :: Program s -> Reader -> Map Text MemberKel -> Chain -> Reading s -> Fresh -> Move -> Maybe Value -> Either Unwritten Locking
```

`KelGroups.Reading` is in the pure library, so that it can run where the members are. `readChain` gives the
group, the application's state and what every action came to. `write` gives what goes beside a payload, the new key included when one is
due, and refuses what the application would. `lineOf` in `KelGroups.Replay` gives the chain from the histories
a server hands out, and `readAt` the same reading at a later time.

To see that a change of key is right, a program makes all its copies again, and in a group of some size
that is most of what a reading costs. `readChecked` names the checks that came out right. A program may keep
the names and give them to the next reading, which makes no copy for those; the first time it gives none.
Signatures, promises, rules and the print of the member's own key are checked as before. A name takes in all
that its check reads, so where anything differs the copies are made again, and a list that is lost, broken or
of another history costs only time. Whoever can write the list can make the program take a wrong change for
right: it is kept where the member's secrets are, and never taken from a file or from a server.

When a move of the group has come by waiting, the server takes only a presence with nothing locked in it, which records the
move: `write` then locks nothing.

A server for such an application runs `nothingInClear`: it is told of the members, judges nothing, and
takes no data in a group that has no key.

## What is proved

| What a member can count on | Theorems |
|---|---|
| **All read the same.** Members who are there for a change of key judge it alike, and from then on have the same keys; with the same keys and rules they have the same state | `same_verdict`, `same_keys`, `told_right_same_keys`, `same_state` |
| **Who comes finds everything**, back to the first key | `newcomer_finds_all` |
| **Who was told wrong is put right** by one right change of key with a copy for them, whatever else they were given | `judged_same`, `one_right_change` |
| **A majority is enough.** When more than half of the admins have signed, and at most half would sign for what is false, a newcomer has every key, from then on; one honest action does it, and every honest admin's counts | `majority_signed_keys_right`, `one_honest_word`, `honest_word_counts` |
| **Who left finds nothing new** | `gone_find_nothing_new` |
| **The key is for those present.** In every action the server takes, the last key was made for the readers of that action and nobody else; an honest member's action is taken, and read | `made_for_present`, `honest_taken`, `honest_is_read`, `honest_only_for_present` |
| **Nobody stops the reading**, whatever they write, as long as the program knows the version of the rules | `nobody_stops_it` |
| **What counted was right**, and what was not right changed nothing | `counted_was_right`, `not_valid_counts_nothing` |

Of the recipe of a copy, for what can be worked out from what a history shows:

| What a member can count on | Theorems |
|---|---|
| **One lock is enough.** With either of the two broken, whoever has the history and all that those gone ever had learns no later key, nor anything written under one | `one_lock_is_enough`, `gone` |
| **A copy opens only where and for whom it was made**: its box has another key for any other group, point of the history or member | `boxKey_bound` |
| **A member needs nothing but their own secret**, and whoever has the group's key can make every copy again | `holder_opens`, `reader_makes_it_again` |
| **What would not do.** A single lock as a fallback, one secret made from the other, randomness that is public or shared with the other lock: each falls when one lock is broken | `curveAlone_falls`, `chained_falls`, `openCoins_falls`, `oneSecret_falls` |

They hold of the model, given locks that open only with their key, and hashes that are not run backwards.
What one lock being enough, and who left finding nothing new, say of a history asks three things of it:

- who is gone is left out of every later change of key, and those changes are made by the recipe;
- no two members have one secret;
- what must stay secret was written under new keys only.

That what is used here is such is an assumption about X25519, ML-KEM-768, XSalsa20-Poly1305 and SHA-512,
and about the way they are put together.
