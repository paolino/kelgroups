# kelgroups — Implementation

## Nix Setup

- **haskell.nix** with GHC 9.8.4
- [keri-hs](https://github.com/paolino/keri-hs) as flake input (KERI events, CESR encoding, Ed25519 crypto, KEL primitives)
- [keri-purs](https://github.com/paolino/keri-purs) as spago git dependency (PureScript KERI events, CESR, Ed25519, KEL replay)
- [keri-lean](https://github.com/paolino/keri-lean) as lake git dependency (generic KERI types for Lean proofs)
- Dev shell includes: cabal, fourmolu, hlint, hoogle, cabal-fmt, just, lean4, mkdocs, purescript, spago

## Cabal Package

**`kelgroups.cabal`** — two libraries, an executable and a test suite:

- the public sublibrary `kelgroups:pure` (`lib/`) depends on `aeson`, `base`,
  `bytestring`, `containers`, `crypton`, `keri-hs`, `mlkem`, `ram` and `text`, none
  of them a database or a web server, so a program without either can replay a group
- the main library (`server/`) adds the SQLite store and the WAI application
- the executable depends on both, `warp`, `wai-app-static` and `time`
- the test suite uses `hspec` and `QuickCheck` and runs the built
  `kelgroups-server` (`build-tool-depends`)

## Library Modules

```mermaid
flowchart TB
    subgraph main["On the server"]
        W["Server: HTTP,<br/>who reads what"]
        S["Kel.Store:<br/>admission, database"]
    end
    subgraph pure["kelgroups:pure"]
        R["Replay, Copy"]
        G["Kel: histories<br/>Group: rules"]
    end
    X["your application"]
    W --> S
    S --> R
    R --> G
    R -->|"asks"| X
```

`kelgroups:pure` needs no database and no web server. Your application judges its own data
and is told every change to the members.

| Module | Library | Role |
|---|---|---|
| `KelGroups.Kel` | pure | Member KELs and the KERI rule on append (`host`, `rotate`, `tip`) |
| `KelGroups.Kel.Codec` | pure | JSON wire form of signed member KEL events |
| `KelGroups.Group` | pure | Group actions, the group rules and admission (`admit`, `step`, `advance`) |
| `KelGroups.GroupView` | pure | What a group shows: members, admins, who is present |
| `KelGroups.App` | pure | What an application plugs in |
| `KelGroups.Replay` | pure | A group and its application state from member KELs |
| `KelGroups.ReadProof` | pure | What a reader signs to sign in |
| `KelGroups.Locked` | pure | The key of a group, its copies, and what is locked with it |
| `KelGroups.Reading` | pure | A group only its members can read: its state, and what goes beside an action |
| `KelGroups.Address` | pure | The address of a server, in its only spelling |
| `KelGroups.Copy` | pure | A whole group in one value, and what a server makes of one |
| `KelGroups.Checkpoint` | pure | The one way a [checkpoint](checkpoints.md) is written, and its print |
| `KelGroups.Vote.*` | pure | Vote substrate for applications |
| `KelGroups.X25519` | pure | What two X25519 keys agree on |
| `KelGroups.ServerKey` | pure | The key a server signs with, as it is written |
| `KelGroups.Said` | pure | What a server signs of its answers, and when two of them, or one and a history, cannot both be true |
| `KelGroups.Kel.Store` | main | The server's state in the database file; action admission |
| `KelGroups.Kel.Disk` | main | The tables beside the histories: what each group has come to, and where its actions are |
| `KelGroups.Access` | main | Challenges and sessions of readers, in memory |
| `KelGroups.Server` | main | WAI application: hosting, admission, signing in and the reads of members |

### Server

`kelApp access kels fallback` routes `POST /kel`, `POST /actions`, `POST /groups` (a group
[moved here](moving-a-group.md)), `GET /server` ([the server's key](#what-the-server-signs)) and
the [reading](#reading) routes (below). An unmatched GET or HEAD goes to an optional fallback
application; any other unmatched request answers 404.

**Executable:** `kelgroups-server <port> <db> [--name <host[:port]>]...` — opens the member KEL
store on the database file, with the system clock and an application that accepts any data, and
runs warp serving `kelApp`, with the static client files (`client/kelgroups-trivial/dist`) as the
fallback. `--name` gives a host name readers reach the server under, as it stands in their
address; without any it answers to `localhost`, `127.0.0.1` and `[::1]` at its port. A deployment
under a public name must give it, the container image included (arguments after the image are
appended), or nobody can sign in. Any other command line prints the usage and exits.

### Member KELs

Each member's own KEL is hosted by the server. A member submits its inception and its
rotations; who may fetch a KEL is said under [Reading](#reading). The server checks the KERI rule on every append, requires
a next-key commitment. A rotation changes no group state. Beside the KERI rule it is refused when
the identity's group has [moved](moving-a-group.md) away, or when the identity was never in a
group and there is no room for it or it has waited too long.

**Identities in no group.** `publicWaiting` keeps 200 events of those who wait for one group
that is here, and 2000 of all others. When that room is full an inception takes it from who has
waited there longest, whose history is deleted; a rotation by one who waits is refused. Who was
deleted sends the same inception again. Those who came before their group was founded may make it
more than 200, until the next one comes. After 30 days an identity that never joined counts as
gone when an inception or a rotation is decided, so its own rotation is answered `unhosted`; it is
deleted when the next one is accepted. A member is not limited. One removed from the group adds at
most 100 events to their own history, until added again. `openMemberKelsWith` takes other limits.
See
[Security design](security-design.md#signing-in-to-read).

```haskell
host :: SignedEvent -> Either KelRefusal MemberKel
rotate :: MemberKel -> SignedEvent -> Either KelRefusal MemberKel
appendInteraction :: MemberKel -> SignedEvent -> Either KelRefusal MemberKel
tip :: MemberKel -> Text
currentKeys :: MemberKel -> ([Text], Int)
signedByCurrentKey :: MemberKel -> ByteString -> Text -> Bool

openMemberKels :: AppRules s -> IO Integer -> FilePath -> IO (MemberKels s)
closeMemberKels :: MemberKels s -> IO ()
submitMemberEvent :: MemberKels s -> SignedEvent -> IO (Either KelRefusal MemberKel)
lookupMemberKel :: MemberKels s -> Text -> IO (Maybe MemberKel)
hostedNow :: MemberKels s -> IO Hosted
```

The rule (`KelGroups.Kel`, pure, over keri-hs events) accepts an event only if:

- its `d` is its SAID; an inception's `i` equals its `d` and its `s` is 0;
- an inception's `a` is exactly one anchor saying what the identity is for (below);
- a rotation or interaction extends the tip: `i` is the KEL prefix, `p` the digest of the last
  event, `s` the last `s` + 1;
- inception and rotation commit to next keys (`n` non-empty, 1 <= `nt` <= |`n`|) and have
  1 <= `kt` <= |`k`|; a rotation's `k` is exactly the previous establishment event's
  commitment, key by key;
- its indexed signatures, over the keri-hs canonical serialization, are valid, at distinct
  indices, and meet the threshold of the controlling keys: an inception and a rotation its own
  `k`/`kt` (a rotation also the prior `nt` over the same revealed keys), an interaction the
  current keys;
- it has no witnesses;
- KERI programs read it as it is written: its version string declares its size in bytes, an
  inception has no configuration traits, and its anchors hold only whole numbers of up
  to 4300 digits and no text with a backspace or form feed, which those programs write in
  another way or do not read.

`Keri.Kel.Append` is not used: it checks a rotation against the prior keys and does not require
a next-key commitment.

`KelGroups.Kel.Store` opens the database file itself and keeps what nothing else there says in eight tables: `server_key`, the
secret of [the key the server signs with](#what-the-server-signs); `last_answer`, the time of the
latest thing it signed; `member_kel_events`,
one row per event (prefix, sequence number, canonical event bytes, signatures, digest; unique on
prefix and sequence number); `group_since`, which holds for a group that came from another
server the address its admins had last moved it to; `waiting_since`, when an identity that
may still be forgotten arrived; `removed_history`, how long the history of one removed from
a group was at their first rotation after that; `group_checkpoint`, the latest
[checkpoint](checkpoints.md) the admins have signed for; and `group_waits`, the groups it
[waits for](moving-a-group.md#leaving-a-server-that-does-not-help). Four more tables hold what
follows from the histories ([below](#working-from-the-disk)). It neither reads nor drops any other table the
file holds. A
submission is decided under an append lock: a refusal writes nothing but the time of its answer; an acceptance is one
transaction, which also forgets who has waited too long, and memory is updated after it commits.
Interactions are group actions, admitted only through `POST /actions` (below).

#### Working from the disk

The server answers and decides from what each group has come to, and never needs its history for it.
Beside the histories, in the same file and in the same transaction as the event that changes them,
it keeps:

| Table | One row for | Holds |
|---|---|---|
| `group_now` | each group | its head, how many actions it has, its state and the application's, as JSON |
| `identity_now` | each identity | whom it is for, since which action it is in the group, how many events it has and the last, and its keys as of the last action it signed |
| `group_line` | each action | its place in the group, and the signer and number of the event it is in |
| `now_format` | the file | how these are written, and by which program |

An action is decided on the light state of its signer's group: the one of a history that was all
read says nothing else (`same_as_with_the_history` of the Lean model, by which a phone goes on from
a checkpoint). The groups used last stay in memory, up to 32. Histories are
read only to be handed over, a few hundred events at a time, and sent as they are read. So the
memory the server needs depends on how big the groups are now, and not on how old they are or how
many.

All of it follows from the histories, which stay whole. `openMemberKels` goes on from it
(`GoingOn`) only when it was made by the program of the same name and is of the same histories:
for each identity as many events and the same last one. Otherwise, or when asked (`Checking`), it
makes it again: every stored KEL is replayed through the rule, every chain rebuilt and the
application replayed, one group at a time, and the file is refused on a violation and left as it
was. So a file of a program that kept the histories only is taken over when it is opened, and one
that such a program has written to since is noticed. What nobody checks when going on is whether
the bytes of an old event were changed on the disk; who reads them checks each. `keptWrongly`
names the groups of which something else is kept than a replay gives; every test that closes a
store expects none.

| Endpoint | Method | Description |
|---|---|---|
| `/kel` | POST | Submit an inception or a rotation; 200 `{"prefix", "sn", "digest"}` |

**What an identity is for.** An inception holds one anchor and nothing else:

```json
{"t": "found"}
{"t": "join", "group": "<group id>"}
```

either of them optionally with `"introduction": "<digest>"`, and each with
`"quantum": "<key>"`, the ML-KEM-768 public key that goes with the first signing key: 1184 bytes in
base64url ([two locks](locked-groups.md#two-locks)). A digest is a canonical CESR
Blake2b-256 digest, and no other label and no `null` is taken. A founder's group is its own
identifier; a joining identity's is the one named. The store keeps it with the KEL, and only that
group takes the identity ([One identity, one group](security-design.md#one-identity-one-group)).

Wire form of a signed event, the POST body and each element of the GET array:

```json
{"event": {"v": "...", "t": "icp", "d": "...", "i": "...", "s": "0", "kt": "1", "k": ["..."],
           "nt": "1", "n": ["..."], "bt": "0", "b": [], "c": [], "a": [{"t": "found", "quantum": "…"}]},
 "signatures": [{"index": 0, "signature": "0B..."}]}
```

A rotation holds one anchor too, `{"quantum": "<key>"}` for the new signing key, and nothing else.
In both, the server asks that the key is there, of its length, and a key by the check of FIPS 203:
every one of its coefficients below 3329. What is written goes with the first signing key of the
event alone.

The event carries exactly the labels keri-hs serializes for its kind, `s` and the
thresholds in hexadecimal; a history returns each event in that canonical byte form.

| Refusal | Status | `error` |
|---|---|---|
| body or event not decodable | 400 | `notDecodable` |
| interaction or receipt at `POST /kel` | 422 | `unexpectedEventKind` |
| SAID mismatch, `i` != `d`, inception `s` not 0 | 422 | `saidMismatch`, `prefixNotSaid`, `inceptionNotFirst` |
| an inception that does not say, and only say, what its identity is for | 422 | `noGroupNamed` |
| an inception without an ML-KEM key, a rotation whose anchors are not one alone | 422 | `noQuantumKey` |
| no next-key commitment, threshold out of range, witnesses | 422 | `missingNextCommitment`, `thresholdOutOfRange`, `witnessesPresent` |
| a declared size that is not its own, configuration traits, a number that is not whole, a backspace or form feed in a text | 422 | `notAsKeriWrites` |
| a key or a promised key of a kind this program does not know, when the signatures it can check hold | 422 | `newerKind` |
| rotation not revealing the committed keys | 422 | `commitmentNotRevealed` |
| signatures invalid or under threshold | 422 | `invalidSignatures` |
| rotation for an unhosted prefix | 404 | `unhosted` |
| rotation of an identity made for a group that has moved; the detail is the new address | 410 | `movedAway` |
| no room for a rotation by an identity that was never in a group | 429 | `tooManyWaiting` |
| rotation by one removed from the group who has added all they may | 409 | `tooManyAfterRemoval` |
| inception of a hosted prefix; `p`/`s` not the tip's successor | 409 | `alreadyHosted`, `notTipSuccessor` |

Refusal bodies are `{"error": <class>, "detail": <text>}`.

#### A kind of key this program does not know

A newer program may write a key, a promised key or a server's key with a code this one cannot read.
What can be checked is checked first, so that a history that was altered is still said to be wrong:

- With a key this program knows, a signature that does not verify is a wrong signature, however it
  is written. Only a signature at the place of a key of a newer kind cannot be checked.
- A promise is the digest of the key's text, so a key of a newer kind that was never promised is
  refused as not promised.
- A new promise, or a server's key, of a newer kind is told only when the signatures of that event
  hold. It is told right after them: what a newer program writes beside a new key it may write in a
  new way, so that is not held against it.
- Where a file or a group holds several histories, one that is only newer does not hide a fault in
  another: the fault is what is said.

What is left (a promised key of a newer kind, or a first event with one) cannot be checked further.
The words then vouch for nothing: *holds a kind of key this program does not know, so it cannot say
whether it is right; a newer version may*.
### Reading

An identity reads its own history, in a group or in none. A group and the histories in it are
read by its current members only. [Security design](security-design.md) says who reads what
and why signing in is shaped as it is. `KelGroups.ReadProof.readProof host reader challenge` is
the text a reader signs.

| Endpoint | Method | Description |
|---|---|---|
| `/challenges` | POST | 200 `{"challenge": <64 hex digits>}` |
| `/sessions` | POST | `{"reader", "challenge", "signature"}`, the signature in CESR; 200 `{"session": <64 hex digits>}` |
| `/kel/<prefix>[?after=<sn>]` | GET | An identity's own history, for that identity |
| `/groups/<gid>` | GET | The [group index](#group-index), for a current member |
| `/groups/<gid>/kel/<prefix>[?after=<sn>]` | GET | The history of an identity that is or was in the group, for a current member |
| `/groups/<gid>/copy` | GET | The [whole group](moving-a-group.md) in one value, for a current member, also after it has moved |
| `/groups/<gid>/news` | POST | `{"have": {"<prefix>": <sn>}}`: the [group index](#group-index) and, in `news`, of each history the events after `sn`, or all of it where none is named; for a current member. With `"most": n`, when more actions than `n` are new, only what goes to the next `n`, whose last one is `cut`; with `"keys": true` too, every change of the group's key as the reader can open it, in `keys`: see [Checkpoints](checkpoints.md#a-long-history-in-pieces) |
| `/groups/<gid>/checkpoint` | GET | The last [checkpoint](checkpoints.md) left here that enough admins have signed, for a current member; `null` when there is none |
| `/groups/<gid>/checkpoint` | POST | Leave a checkpoint here, by a current member: 200 when it is of this history and more of its admins have signed for it than have not; one of the same action as the one held, or of an earlier one, changes nothing |

A read carries `Authorization: Bearer <session>`; a history answers the events oldest first,
each with its signatures, and with `?after=<sn>` those whose `s` > `sn` (`[]` past the tip).
Other query keys of a history are ignored. A client that already holds a validated KEL
up to `sn` fetches only `?after=<sn>` and checks that the answer extends its tip.

| Refusal | Status | `error` |
|---|---|---|
| `after` not a canonical non-negative decimal (checked first) | 400 | `badQuery` |
| a sign-in body that does not decode | 400 | `notDecodable` |
| challenge unknown, used or over; reader not hosted; signature not by a current key | 401 | `notProven` |
| no session, one unknown or over, or keys replaced since sign-in | 401 | `notSignedIn` |
| signing in under a name that is not the server's | 421 | `wrongServerName` |
| a checkpoint that is not of the history here | 422 | `badCheckpoint` |
| a checkpoint that too few admins have signed for, with those who have not | 403 | `notVouched` |
| no current member of the group, or no such group | 403 | `notAMember` |
| another identity's history outside a group, hosted or not | 403 | `notYourHistory` |
| a history of an identity never in the group, hosted or not, unless an admin asks and it was made to join | 404 | `notInThisGroup` |

`KelGroups.Access` makes challenges and keeps sessions in memory (`newAccess` takes the `Limits`, the
predicate saying which host names are the server's, and the clock). Each read is decided and answered
from one committed state of the group (`groupNow`), and every answer carries `Cache-Control: no-store`.
A history only grows, so what is sent of it after that is the history of that state. Should the group
be put away meanwhile, the answer breaks off.

### Group actions

A group action is an interaction event (`ixn`) in the signer's hosted KEL whose `a` holds
exactly one group anchor. The signer is the event's `i`, its KEL link the event's `p`; the
anchor names the group, the payload, `prev` (the digest of the group head the action extends)
and `time` (when it was signed, in seconds). The group chain is nothing but the `prev` links.

```json
{"payload": {"t": "genesis", "config": <config>, "server": "<server key>"}, "time": 1800000000}
{"group": "<group id>", "payload": <payload>, "prev": "<head digest>", "time": 1800000000}
```

```json
{"silence": 2592000, "wait": 604800, "threshold": {"t": "moreThan", "num": 1, "den": 2}}
```

The settings also hold `"rules": n`, the version of the application's rules, when it is not the first.
In a group that has a key, `"key"` and `"locked"` can be beside the payload:
[Groups only their members can read](locked-groups.md).

A genesis names the key of the server it is sent to, which the group accepts by it
([What the server signs](#what-the-server-signs)). It names no group and no `prev`: its group id is its signer's identifier, whose
inception says that it founds one, and its signer becomes the sole member and admin. So an
identity founds one group, the same on every server.

| Payload | Effect |
|---|---|
| `{"t": "genesis", "config": c, "server": k}` | the group exists with these settings, on the server with the key `k` |
| `{"t": "add", "member": x}` | `x` is a member |
| `{"t": "propose", "mutation": m}` | a proposal is open; its id is this action's digest |
| `{"t": "approve", "proposal": id}` | the signer approves it |
| `{"t": "withdraw", "proposal": id}` | the open proposal is gone; only its proposer may sign this |
| `{"t": "leave"}` | the signer is neither member nor admin |
| `{"t": "present"}` | nothing but the signer being present |
| `{"t": "app", "data": d}` | judged by the application |

A mutation is `{"t": "remove" | "grant" | "revoke" | "elect", "member": x}` or
`{"t": "configure", "config": c}` or `{"t": "accept", "key": k}`, the key this server signs with
from now on, or `{"t": "move", "to": address, "key": k}`, where the address is a host
name in lower case, with its port when it is not the usual one, and `k` the key of the server
there. Any other shape — no anchor, two anchors, a missing or extra
key, an unknown tag — is not a group action. An action without a `time` was recorded by an
earlier version of the server: it is not migrated, and a database holding one does not open.

```haskell
step :: Integer -> Group -> Move -> Stepped
advance :: Integer -> Group -> (Group, [Happening])
membershipOk :: Integer -> (Text -> Either GroupRefusal ()) -> Group -> Move -> Either GroupRefusal ()
admit :: Integer -> Hosted -> SignedEvent -> Either GroupRefusal Admitted
rebuildChains :: Map Text MemberKel -> Either String (Map Text Chain)

replayGroup :: AppRules s -> Map Text MemberKel -> Text -> Text -> Either ReplayError (Group, s)
advanceTo :: AppRules s -> Integer -> (Group, s) -> (Group, s)

admitAction :: MemberKels s -> SignedEvent -> IO (Either GroupRefusal Admission)
deliverAction :: MemberKels s -> SignedEvent -> IO (Either GroupRefusal Admission, Maybe Said)
lookupApplication :: MemberKels s -> Text -> IO (Maybe (Group, s))
```

`KelGroups.Group` is pure and uses the Lean model's words. The rules it applies are
[Group rules](group-rules.md).

`KelGroups.Kel.Store` admits under the same lock as `POST /kel`, so a rotation and an action
of one member never interleave. An admission is one transaction, with the interaction row and
what the group comes to, then the
in-memory value is replaced, so the KEL tip and the group head advance together or not at all.
A submission whose event and signatures are already in the signer's KEL is a retry: it answers
the original success body and stores nothing. Opening the database without [going on](#working-from-the-disk) rebuilds every chain
from the hosted KELs, replays the application over it and refuses to open if an interaction is not a group
action, or a group is not one `prev`-linked line from its genesis whose every action meets the
rules at its position. The server's clock is not consulted on replay: times only have to not go
back.

`KelGroups.Copy` is a whole group in one value, `{"copy": "kelgroups 1", "group": id, "kels":
[[event, ..], ..]}`, and `startGroup` what a server makes of one: the histories are checked and
the chain rebuilt as on opening a database. `startFrom` stores the result, in one SQLite
transaction, with the address the admins had last moved the group to. The group is served as long
as that is still so (`movedAway`). A copy whose history does not reach this address with this
server's key is stored too, and the group is not served: the server waits for the admins to
[say that it comes](moving-a-group.md#leaving-a-server-that-does-not-help) (table `group_waits`).
While it waits it takes of the group only those signatures and longer copies that go on from what
it has, and the members' changes of their own keys; its members can read what it holds. A server
that the group has left takes a copy only if it has every action recorded there (`lacksRecorded`),
and goes on saying where the group went while it waits for it again (table `group_waits`, column
`had_left`). Why, and what a copy cannot prove, is in [Moving a group](moving-a-group.md).

A copy is always a whole history. A [checkpoint](checkpoints.md) is held beside the history and
never in its place (table `group_checkpoint`): `KelGroups.Kel.Store.holdOut` takes one that fits
the history here (`KelGroups.Checkpoint.fits`), and looks again when it opens the database. What is
locked in it the server cannot read; a member who has the history can
(`KelGroups.Reading.checkpointIsTrue`). `KelGroups.Reading.checkpointOf` makes the checkpoint of the
last action from what a member has read, and `KelGroups.Checkpoint.checkpointPrint` is what the
admins sign with the action `{"t": "vouch", "at", "print"}`. A client says to
`KelGroups.Replay.lineOf` where it begins: at the founding, from its own checkpoint, or from one it
was given, which more admins must have signed than not. `KelGroups.Reading.readOn` then reads on
from there, with what the earlier reading said of who has signed for the reader's keys. `KelGroups.Reading.Program` asks the
application for `save` and `load`: the whole state as a value, and back. What `save` leaves out
is lost.

| Endpoint | Method | Description |
|---|---|---|
| `/groups` | POST | Take a group from its copy, sent by anybody: 200 `{"group"}` when its history ends with the move to the name the request was sent to, and it is served; 202 `{"group", "waits"}` when it does not, and the server waits at that address |

Starting a copy without the admins is a recovery and is for whoever runs the server: `startFrom`
with `Recover`. Where the group is served, that gives it back actions the server lost: only a copy
with every action it holds is taken. `startOver` puts away what the server holds, handed over to be
kept, and starts from another history, which waits for the admins wherever it puts the group.
`KelGroups.GoingBack` is the rule for a device that had read what was put away. A server that wants a say in which groups come to it puts it before this endpoint, as before the
action that creates a group: the group's id is its founder's identifier.

| Refusal | Status | `error` |
|---|---|---|
| not a copy of a group | 400 | `notDecodable` |
| sent to a name that is not this server's | 421 | `wrongServerName` |
| a history that breaks the KERI rules, with the reason | 422 | `badHistory` |
| a history of an identity of another group, or given twice, with the identifier | 422 | `notOfThisGroup` |
| actions that are not one line that meets the rules, with the reason | 422 | `badLine` |
| the last action ahead of the server's clock | 422 | `copyAhead` |
| the application refuses an action | 422 | the application's own name |
| the name the request was sent to is not written as a server's address; the detail is where the history moves the group, or empty | 403 | `notMovedHere` |
| the group is served here | 409 | `stillServed` |
| an admin has said here that the group comes: no other copy is taken | 409 | `signedToComeHere` |
| a history other than the one recorded here, or a copy that parts from the one waiting here, with the identifier | 409 | `diverges` |
| the group has left this server, and the copy lacks actions that are recorded of it here | 409 | `lacksRecorded` |

`stillServed`, `signedToComeHere`, `diverges` and `lacksRecorded` are answered only for a copy that
some server would take, so that nobody learns from them which groups are here.

| Endpoint | Method | Description |
|---|---|---|
| `/actions` | POST | Admit a signed group action (wire form of `POST /kel`); 200 `{"group", "head", "prefix", "sn", "said"}`, the same for an identical retry but for `said`, which is of now |

A refusal stores nothing. `said` is [what the server signs](#what-the-server-signs).

| Refusal | Status | `error` |
|---|---|---|
| body or event not decodable | 400 | `notDecodable` |
| not exactly one well-formed group anchor | 400 | `notAGroupAction` |
| not an interaction | 422 | `unexpectedEventKind` |
| SAID mismatch; signatures invalid or under threshold | 422 | `saidMismatch`, `invalidSignatures` |
| a server's key of a kind this program does not know, when the signatures hold | 422 | `newerKind` |
| signer not hosted | 404 | `unhosted` |
| signer not a member at the action's time, or a group id with no chain | 403 | `notAMember` |
| `p`/`s` not the tip's successor; `prev` not the head; genesis of an existing id | 409 | `notTipSuccessor`, `prevNotHead`, `groupExists` |
| time before the group's last action | 409 | `timeBeforeLast` |
| time ahead of the server's clock, or more than 300 seconds old | 422 | `timeAhead`, `timeTooOld` |
| settings not above 300 seconds, or a threshold out of range | 422 | `invalidConfig` |
| an admin's action by a member who is no admin | 403 | `notAnAdmin` |
| add of an identity whose KEL is not hosted | 404 | `memberNotHosted` |
| add of an identity made for another group, or to found another | 422 | `madeForAnotherGroup` |
| genesis by an identity made for a group | 422 | `notAFounder` |
| add of a member; remove or grant of a non-member | 409 | `alreadyMember`, `targetNotMember` |
| grant or election of an admin; revoke of a non-admin | 409 | `alreadyAdmin`, `targetNotAdmin` |
| the action would leave members and no admin | 409 | `lastAdmin` |
| no open proposal with this id | 404 | `noSuchProposal` |
| the signer approved it already | 409 | `alreadyApproved` |
| a proposer approving while another voter is present | 403 | `ownProposal` |
| an election while an admin is present, or of a silent member | 409 | `adminPresent`, `candidateSilent` |
| a move to where the admins last moved the group | 409 | `alreadyThere` |
| anything but the word that it comes here, for a group the server waits for; the detail is the address it waits at | 409 | `waitingForAdmins` |
| a "come" to a server that serves the group | 409 | `groupIsHere` |
| a "come" the admin has given already | 409 | `alreadySaid` |
| a genesis naming another server's key; the detail is this one's | 409 | `keyOfAnotherServer` |
| accepting the key the group accepts already | 409 | `alreadyAccepted` |
| a new action in a group that has moved (an identical resend is still answered as the first time); the detail is the new address | 410 | `movedAway` |
| the application refuses its data | 422 | the application's own name |
| an older version of the application's rules is proposed | 409 | `olderRules` |
| a version of the application's rules that the server has not is asked for, by founding the group with it, proposing it or approving it; the detail is the version | 409 | `rulesNotHere` |
| what is asked of a group that has a key, or of one that has none | 409, 422 | see [Groups only their members can read](locked-groups.md#the-wire-form) |

### What the server signs

A server orders the actions of a group. It signs what it says of that order, so that whoever
keeps an answer can show it later.

- `GET /server` answers `{"key": k}` to anybody, and to the page of any other server: `k` is a
  CESR Ed25519 key (`D…`), made at the server's first start and kept in its database.
- The group accepts a key in its genesis, by a vote (`accept`) or with the vote that moves it.
  The [index](#group-index) gives the accepted one as `server`. An answer signed with another key
  is worth nothing to the group.
- The answers to `POST /actions`, and `GET /groups/<gid>`, carry `said`:

```json
{"said": {"key": "D…", "text": "kelgroups last\n<group>\n<count>\n<head>\n<time>", "signature": "0B…"}}
```

There are two texts, of lines joined by a line feed, without a last one:

| First line | Then | It says |
|---|---|---|
| `kelgroups last` | group, number of actions, digest of the last, time | this is how far the group's line goes, and where |
| `kelgroups refused` | digest of the action, digest of the group's last action, the signer's last event, time | this action was not recorded |

- **Two answers that cannot both be true** (`clash`): the same number of actions of one group and
  another last action, whatever their times; or fewer actions at a later time. An answer has the
  time the server read when it decided. When the clock is put back, also between one run and the
  next, answers have the time of the latest one until the clock is past it.
- **An answer a history denies** (`contradicts`): the line has, at that place, another action or
  none. Compare it with a line at least as new.
- A refusal is signed when the event holds together and is signed by its signer's current keys.
  Only a current member is told the group's last action in it; anybody else reads `-`, whether or
  not there is such a group.
- An identical retry says how far the group goes now, and only to a current member.

The proof is the two signatures, and needs nobody's memory. What it is worth, and what it cannot
show, is in [Security design](security-design.md).

Whoever has the database has the key: a copy of the file is enough to sign in this server's name.
A server that loses its database has another key. A group recovered from a copy still accepts the
key it had, until its admins accept the new one by a vote.

### Application

```haskell
data AppRules s = AppRules
    { appStart :: s
    , appChange :: Happening -> s -> s
    , appJudge :: Integer -> Threshold -> GroupView -> Text -> Value -> s -> Either AppRefusal s
    }
```

`appChange` is told every change to the members in order, with the group before and after and
the vote threshold then in force; it cannot refuse one. `appJudge` judges the signer's data on a
view in which the signer is present. `noApp` accepts everything.

The first argument of `appJudge` is the time the action was signed at, in seconds: the one the
group is run forward to. It is in the history, so the answer is the same when the action is
submitted and whenever the history is read again.

It is the signer's time. The server takes a whole second `t` when it is not before the previous
action's time, not before `now - 300` and not after `now`, its own clock. So an application that
takes an action only when `t < D` can still be given one until the server's clock reads `D + 299`,
and only if the action before it is also dated before `D`.

### Group index

`GET /groups/<gid>` tells a reader where a group's history lies and what it must know before
signing, as of the group's last action. It is not evidence: a reader fetches the KELs it names
and re-checks everything.

```json
{"head": "<digest>", "kels": [{"prefix": "<prefix>", "tip": "<digest>"}],
 "members": ["<prefix>"], "admins": ["<prefix>"], "silent": ["<prefix>"],
 "settings": <config>, "time": 1800000000,
 "proposals": [{"id": "<digest>", "proposer": "<prefix>", "mutation": <mutation>,
                "approvals": ["<prefix>"], "due": null}],
 "coming": [{"admin": "<prefix>", "to": "<address>", "key": "<server key>"}],
 "movedTo": null, "waits": null, "checkpoint": null, "server": "<server key>",
 "said": {"key": "…", "text": "…", "signature": "…"}}
```

`movedTo` is the address the group has [moved to](moving-a-group.md), null while it is served here.
`waits` is the address this server waits for the group at, null when it serves it; `coming` is
what admins have said so far about where the group comes. A server that the group left and that
waits for it again says both, until the group has arrived. `checkpoint` is the action of the
[checkpoint](checkpoints.md) that is held here, null when there is none.

An admin says it with the payload `{"t": "come", "to": "<address>", "key": "<server key>"}`. Its
anchor carries nothing beside it, also in a [group that has a key](locked-groups.md). It opens no
proposal: the group is there once more than half of all the admins, silent or not, have said the
same address and key with no other action between.

`kels` lists, sorted by prefix, every identity that signed an action of the group or was added to
it, former members included, with the tip of its history. It answers current members only
([Reading](#reading)).


## Client

The PureScript client (`client/kelgroups-client`) holds no trust in the server: it fetches every
member KEL of a group, re-checks each with the server's KERI rule, replays the group from the KELs
alone, and signs only against a view that a sync produced without refusal. Two clients with the same
KELs see the same group, whatever order the KELs arrive in.

| Module | Role |
|---|---|
| `KelGroups.Client.Exact` | JSON kept with its source text, and written in the server's canonical form; integers of any size |
| `KelGroups.Client.Locked` | The key of a group, its copies and what is locked with it, the same bytes as `KelGroups.Locked` |
| `KelGroups.Client.Kel` | The wire form of a signed event and the KERI rule of `KelGroups.Kel` (`validateKel`, `extendKel`) |
| `KelGroups.Client.Rules` | The group rules (`admit`, `step`, `advance`, `membershipOk`) |
| `KelGroups.Client.Group` | Anchor wire form, `replayGroup`, `signAction` |
| `KelGroups.Client.Sync` | The `Transport`, `sync` and refresh, `submit` with identical resend, `act` (sign, submit, re-sign on a stale head or tip), `taken` |
| `KelGroups.Client.Reader` | Signing in with a member's current key and reading with the session |
| `KelGroups.Client.Api` | `httpTransport` over a reader: the group, its histories, the reader's own history, `POST /actions`; `askServerKey`, the key a server says it signs with; `systemClock` |
| `KelGroups.Client.ServerKey` | The key a server signs with, in its only spelling |
| `KelGroups.Client.Said` | [What the server signs](#what-the-server-signs): `holds`, `clash`, `contradicts` |
| `KelGroups.Client.Address` | The address of a server, in its only spelling |
| `KelGroups.Client.Copy` | A whole group in a file: `downloadCopy`, `readCopy` (every signature checked and every action performed again), `startCopy` where the admins moved the group |
| `KelGroups.Client.Jwk` | Ed25519 key export and import as JWK |

```purescript
validateKel :: Array SignedEvent -> Either SyncRefusal ValidatedKel
extendKel :: ValidatedKel -> Array SignedEvent -> Either SyncRefusal ValidatedKel
kelHome :: ValidatedKel -> Prefix
kelIntroduction :: ValidatedKel -> Maybe Digest
kelQuantumFor :: ValidatedKel -> String -> Maybe String
inception :: { purpose :: Purpose, introduction :: Maybe Digest, keys :: Array String, signingThreshold :: Int, nextKeys :: Array String, nextThreshold :: Int, quantum :: String } -> Event
replayGroup :: GroupId -> Digest -> Map Prefix ValidatedKel -> Either SyncRefusal GroupView
signAction :: Signer -> BigInt -> GroupView -> Payload -> Either SyncRefusal SignedEvent
sync :: Transport -> GroupId -> Maybe GroupView -> Aff (Either SyncRefusal GroupView)
syncHeard :: Transport -> GroupId -> Maybe GroupView -> Aff (Either SyncRefusal { view :: GroupView, word :: Word })
submit :: Transport -> SignedEvent -> Aff Submission
act :: Effect BigInt -> Transport -> Signer -> GroupView -> Payload -> Aff (Either SyncRefusal Submission)
taken :: Transport -> Prefix -> Digest -> Aff (Either SyncRefusal Boolean)
newReader :: String -> Signer -> Effect Reader
readerGet :: Reader -> String -> Aff { status :: Int, body :: String }
httpTransport :: Reader -> Transport
```

**Signing in.** A `Reader` is a member's key and one server address. It asks for a challenge, signs
the four lines of [Signing in to read](security-design.md#signing-in-to-read) with the host name of
the address it was given (never one an answer states), and keeps the session in memory. It signs no
challenge that is not plain hexadecimal. When the server no longer takes the session it signs in
once more; a refusal is the answer of the read, so `sync` reports it as `Transport {status, detail}`.
A replaced key needs a new reader.

**Validation.** Every fetched KEL is checked event by event with the rule of
[Member KELs](#member-kels): SAID, inception prefix and `s`, tip succession, next-key commitment,
thresholds, no witnesses, revealed commitments, signatures at distinct indices of canonical keys
meeting the threshold (a rotation also the prior `nt`). A failure refuses the sync as
`KelInvalid {prefix, s, reason}`, the reason being the server's refusal class. A key, a promised
key or a server's key written as CESR writes one with a code this program does not know was made by
a newer program. [What can be checked is checked first](#a-kind-of-key-this-program-does-not-know);
only when it holds is the history refused as `NewerKind {prefix, s}`, both on a first read and on a
refresh. An event whose `s` is
past the successor of the tip while its `p` is not the tip, or a first event that is no inception
past `s` 0, means events are missing: `Gap {missing: <its p>}`. An interaction that is not exactly
one group anchor refuses its KEL (`notAGroupAction`).

**Walk and fold.** From the index head, every `prev` is looked up among the group actions of the
validated KELs back to the genesis of the group (Lean `ChainLine`); actions that extend
the head are followed to the end of the line. A digest found nowhere is a `Gap`; an action of the
group off that one line, a second action on one `prev`, or a `prev` (or head) in another group is
`NotOnLine` (the smallest such digest). The group is stepped along the line; each action must
meet the group conditions of admission at its position (the founder signs the genesis of its own
identifier, times not going back, a member signs,
`membershipOk`, an added identity made for this group and counting as hosted when its KEL is among
the validated ones), else
`RuleViolation {digest, class}` with the server's class. The result is a `GroupView`: group, head,
chain, roster, the rest of the group's state and the validated KELs.

**Sync and refresh.** `sync` reads the group index, fetches every history it names from the group (an empty answer counts
as absent) and replays. A KEL must validate as the prefix it was fetched for, and the index must name
each prefix once; otherwise the sync is refused, so no answer can stand in for another KEL. With a previous view it refreshes: a KEL whose tip did not move is kept, a
moved one is fetched as `?after=<local s>` only and must extend the local tip and pass the rule, else
`HistoryRewritten {prefix, s}`; a new prefix is fetched whole; a known prefix the index no longer
names is kept. Validated history is never fetched again. A failed or refused read is
`Transport {status, detail}`; no refusal yields a view.

**The server's word.** `syncHeard` also says what the server's signed answer is worth beside the
group it showed: `Agreed` with the key the group accepts and with its history, `Denied` by that
history, signed by an `OtherKey`, or `Unsigned`. None of them refuses the sync, because the history
is proved without it. Keep the last `Agreed` answer and those of `submit` (`said`), and hold a
later one against them with `clash`: that is the proof when a server tells two stories.

**Signing and retry.** `signAction` signs an interaction on the signer's validated tip (`p`) whose
anchor extends the view head (`prev`), at the given time or the group's last one if that is later,
with the signer's key at its index among the current keys;
a signer whose KEL is not in the view, or whose key is not current, signs nothing (`NotSigner`).
`submit` posts it and, when no answer arrives, resends the identical bytes (three attempts in all);
the server answers an identical resend as its admission, so the action lands once. `act` signs,
submits and, on a 409 `prevNotHead` or `notTipSuccessor`, refreshes, re-validates and signs again
against the new head and tip (five rounds at most); any refusal of the refresh stops it with nothing
more sent. An answer changes nothing locally: an own action becomes history (usable as `p`, counted
in the view) only once a later sync sees it in the server's KEL and on the chain.

**What became of an action.** Only the server's admission of the action (a 200 naming its digest) is
believed as it stands. After anything else, a refusal included, `submit` reads the signer's own
history, so the transport must read as the signer:

| `Submission` | When |
|---|---|
| `Admitted {group, head, prefix, sn, said}` | the server admitted it, or the history holds it |
| `Refused {status, error, said}` | the history does not hold it; this came back, from the server or on the way |
| `Unanswered` | the history does not hold it; nothing came back |
| `Unknown {digest, why}` | the history could not be read; `taken` asks again |

**Leaving** is an action like any other. Once out, a member reads the group no more, but their own
history stays theirs, so an `Admitted` leave is known whatever happened to the answer; the caller
then lets the group go.

| `SyncRefusal` | When |
|---|---|
| `KelInvalid {prefix, s, reason}` | a fetched KEL breaks the KERI rule, or holds a non-group interaction |
| `Gap {missing}` | a digest the walk or a KEL needs is nowhere in the fetched KELs |
| `NotOnLine {digest}` | an action of the group is on no single line from its genesis |
| `RuleViolation {digest, class}` | an action breaks the group conditions at its position |
| `HistoryRewritten {prefix, s}` | a refreshed suffix does not extend the local tip or breaks the rule |
| `NotSigner {prefix}` | no usable signing key for the view |
| `NewerKind {prefix, s}` | the history holds a kind of key this program does not know, and what can be checked holds |
| `Transport {status, detail}` | a read failed or was refused |

`client/kelgroups-trivial` is a read-only group viewer over `sync` and `httpTransport`: a member's
identifier and current key, which only sign the server's challenge and stay in the page's memory,
and a group id; then the head, the roster and the chain, or the refusal with its missing digest. It
signs no action; key custody is not part of it.

Not established by replay: a server that serves a consistent stale snapshot (an old head with the
KELs cut after it) cannot be told from an honest one. The client rebuilds each event's own fields in
the server's canonical form and keeps the text of its anchors as received, then checks that: spacing
between the event's own fields does not matter, a space added inside an anchor makes it fail. Application data handed to an application is an ordinary JavaScript value, in which
integers past 2^53 are rounded.

## Lean 4 Model

Digests, SAIDs and signatures (`KERI.Crypto`) are imported from
[keri-lean](https://github.com/paolino/keri-lean). The model of the rules is
`lean/KelGroups/Sovereign`: actions and settings (`Types`), the group and its step
(`Membership`), the server state and admission (`Admission`), leaving a server for another (`Place`,
`Fly`), going back to another history (`GoingBack`), what a server signs (`Answers`), the key of a group and what is read with it (`Locked`,
`Keeping`, `Reading`), and the scenarios the rules are checked against (the files whose name ends in
`Example`), which `lake build` evaluates. The Haskell suite runs the group
scenarios case by case. The client suite runs a selection of them.

`lake build` also checks the proofs, and `Axioms` fails the build if one of the theorems it lists
depends on anything but Lean's standard axioms. They hold of the model for any digests and
signatures that satisfy the stated assumptions.

### What is proved

| What a member can count on | Theorems |
|---|---|
| **Nothing is taken unsigned.** A first key and a new key have signed their own event, and an action is signed by the key in force where it stands | `nothing_is_taken_unsigned` |
| **The group never stalls**, moving aside. In the model of the group's rules, which has no other server to go to, from every group the server can reach, a member whose key works and with no removal of them open can, by their own actions alone, be an admin who is present, and then have a removal or revocation of someone else, a grant or a settings change enacted | `becomes_admin`, `admin_enacts` |
| **No decision on fewer approvals than its majority**, which is at least half of those who vote. A vote takes effect with a majority of all admins with a say at that moment, or at its deadline after a majority of those present had approved it at every recorded action of the wait | `passesFull_needs`, `passesPresent_needs`, `Majority.half`, `advance_decides`, `judge_decides`, `deadline_was_approved` |
| **Nobody decides their own removal among three or more admins.** A removal of an admin, or the end of their role, passes only with an approval from another present admin, who is the proposer only if no other admin is present | `admin_concerned_cannot_decide` |
| **No surprise.** A deadline is at least `wait` after the action that set it, and while the proposal stays open and approved no action moves it, a change of `wait` included | `no_surprise`, `waited`, `deadline_kept` |
| **One history, one group.** Two chains with the same head are the same chain | `chain_of_head`, `one_answer` |
| **One identity, one group.** Nobody is a member of two groups or acts in two; no identity is added to a group other than the one it was made for or founds; a group has the identifier of its founder | `one_group`, `acts_in_one_group`, `made_for_another_refused`, `founder_is_the_group` |
| **A return is counted.** A silent admin who signs is among the admins present, if they are still an admin after that action | `return_restores` |
| **Nobody lapses early**, before the shortest silence period in force or proposed | `no_early_lapse_reachable` |
| **A moved group is closed where it was.** Once the vote is recorded that server records nothing more in the group's chain, nor in the histories of identities that were made for it, until the group is started there again. A new identity naming it can still be hosted | `nothing_after_move`, `only_presence_when_due` |
| **It is the same group elsewhere.** A copy that has all of a group's history starts that whole history, a started group goes on from it, what holds of every group holds of it, and where the admins did not move it only a recovery starts it | `nothing_lost`, `started`, `lives_reachable`, `same_after_move`, `no_quiet_second` |
| **Leaving works**, in a group this server still serves and with no move of it come due, unless it would leave members without an admin; the application has no say over anything but its own data, and what it refuses is not stored | `leave_admitted`, `judge_irrelevant`, `app_was_accepted` |
| **No device goes back without the admins it knew.** A device leaves an action or a change of key it had read only with its owner's yes, for an arrival it had not seen that more than half of the admins it knew stand by. Fewer never take it there, whatever history they write, and two ways back share an admin | `goes_back_only_with_the_admins`, `never_back_unasked`, `a_replaced_key_stays_replaced`, `a_few_admins_never_take_it_back`, `two_ways_back_share_an_admin` |
| **A server that lost actions can be given them back**, and nothing it holds goes; one that starts over from another history only waits for the admins | `given_back_nothing_goes`, `another_history_is_not_given_back`, `started_over_it_waits` |
| Admission appends to one KEL and one chain at once, or changes nothing; an action is admitted at most once; a stale tip is refused | `admit_iff`, `admit_atomic`, `rotate_effect`, `admitted_prev_is_head`, `chain_is_line`, `replay_refused`, `resend_refused`, `stale_p_refused`, `stale_after_rotation`, `stale_after_action`, `stale_forever` |
| Membership is gained only by being added; every admin is a member and a group with members has an admin; time never goes back | `admitted_signer_member`, `admitted_admin_signer`, `member_gained_only_by_add`, `nonmember_refused`, `leave_removes_signer`, `removed_not_member`, `admin_guard`, `time_never_goes_back` |

Becoming a present admin takes at most until the latest instant the group has recorded, plus the
longest silence period and the longest wait in force or proposed, plus the clock skew and two
seconds. From there, with that admin the only member present and no other proposal under way, one
further change takes at most the clock skew plus `wait`.

### What no longer holds, and what is not proved

- A leave does not necessarily change only the leaver: votes that fell due happen first, and
  judging the open proposals afterwards can enact one that had no majority while the leaver counted.
- Removing, granting and revoking are votes, so no single admitted action does them.
- Who is an admin is judged when the action arrives, after what was due by then has happened.
- A member with a removal of them open is not promised anything by the first theorem: that removal
  can pass while they act.
- Approvers may fall silent between the last recorded action and a deadline; the deadline stands.
- That the Haskell server and the PureScript client follow the model is checked by tests, not proved.

## Tests

Many checks of the `invariants` suite (Hspec + QuickCheck) are named by an invariant and a
layer (`/rule` pure, `/store` SQLite file, `/http` warp and http-client, `/cli` the executable).
Not all are, so the names are no complete list of what is checked.
Events are built by legitimate signing with real Ed25519 keys and next-key commitments.

| Test module | Scope |
|---|---|
| `MemberKelSpec`, `MemberKelStoreSpec`, `MemberKelServerSpec` | The KERI rule, the store and `POST /kel`, `GET /kel`; the executable |
| `NeverStallsSpec` | The group rules: the Lean scenarios case by case, and properties over generated histories |
| `ServerRulesSpec` | Clock tolerance, the application's refusals and the state read over HTTP |
| `GroupSpec`, `GroupStoreSpec`, `GroupServerSpec` | Group action admission: rule, store (concurrency, retry, atomicity, reopen), `POST /actions` |
| `GroupMembershipSpec`, `GroupMembershipStoreSpec`, `GroupMembershipServerSpec` | Membership and admin rules: generated sequences against an oracle of the rules, store, `POST /actions` |
| `ServerIdentitySpec` | The one key a server holds signs its answers, and the executable neither takes it in nor gives it out |
| `SaidSpec` | What a server signs, and to whom it says what |
| `LeaveSpec` | A group leaving a server that does not help |
| `NewerKindSpec` | A history with a kind of key this program does not know |
| `MlKemSpec` | ML-KEM-768 against the values of FIPS 203 |
| `MoveSpec` | A copy of a group, the server a group left, the one that starts it, and `POST /groups` |
| `DiskSpec` | A store that [works from the disk](#working-from-the-disk) says what the histories say: reopened, taken over, written to by an earlier program, with more groups than stay in memory |
| `InterruptionSpec` | An admission stopped at named points, by killing the program and by an exception |
| `LockedSpec`, `LockedGroupSpec` | The bytes of the recipe; groups with a key played by honest members and by cheats, and over generated runs |
| `CheckpointSpec` | A member who has everything and one who begins from a checkpoint, over generated runs: nobody can tell them apart; who has to sign, what a server holds out, and what is refused |
| `WaitingSpec` | What is kept of identities that are in no group |
| `VoteGroupViewSpec`, `VotePropertySpec`, `VoteWitnessSpec` | The vote machine for applications (`KelGroups.Vote.*`): the roster it reads, the Lean theorems as properties, the Lean examples |
| `GroupIndexServerSpec` | The group index and `?after=<sn>` over generated membership runs |
| `ReadAccessServerSpec` | Who reads what, signing in, the bounds, and the names `kelgroups-server` answers to |

The client checks (`client/kelgroups-client/test`) print a line per check, most of them
`PASS <ID>/<layer> <description> cases=<n>`; the key export checks print short numbers of their
own. A line starting `FAIL ` makes the run exit non-zero. The layers are
`/unit` on legitimately signed fixtures, `/e2e` against a real `kelgroups-server` on a fresh database
that the suite builds through `POST /kel` and `POST /actions`; adversarial `/e2e` cases wrap the real
HTTP transport and remove an event from a real KEL answer, a prefix from a real index, or lose an
answer after the server received the request.

| Test module | Scope |
|---|---|
| `KelSpec` | `INV-41-KEL/unit`: every clause of the KERI rule on inception, rotation and interaction; non-group interactions |
| `PurposeSpec` | `INV-61-INCEPTION/unit`: what an inception may say, and the way the client writes it |
| `RulesSpec` | The group rules: a selection of the Lean scenarios against the client |
| `MoveSpec` | Addresses, the vote that moves a group, a server that says a group has left, and the reading of a copy |
| `LockedSpec`, `LockedGroupSpec` | The same bytes as the server's side; what is asked of a new key on replay, and its wire form |
| `ExactSpec` | `exact-bytes/unit`: integers past 2^53 and application keys like numbers, read, computed and signed as the server does |
| `GroupSpec` | `INV-41-SAME/unit`, `INV-41-GAP/unit`, `INV-41-RULE/unit`, `INV-41-LINE/unit`: replay over generated one- and two-group KEL sets; `INV-61-ONE-GROUP/unit`: who is added and who founds |
| `SyncSpec` | `INV-41-OWN/unit`, `INV-41-REWRITE/unit`: sync, refresh and own history against an in-memory stand-in for the server |
| `E2ESpec` | `INV-41-SAME/e2e`, `INV-41-GAP/e2e`, `INV-41-RETRY/e2e`, `INV-41-RACE/e2e`, `INV-41-OWN/e2e`, `exact-bytes/e2e`, `INV-44-READ/e2e` (who reads a group), `INV-61-INCEPTION/e2e` and `INV-61-ONE-GROUP/e2e` (the server and the client refuse the same bytes) against the real server |
| `JwkSpec` | Key export and import as JWK |
| `ReaderSpec` | `INV-44-SIGNIN/unit`: what a reader signs, and when it signs in again |
| `SubmitSpec` | `INV-44-OUTCOME/unit`: what became of a posted action, whatever came back |
| `SaidSpec` | What a server signs, held against a history and against another answer |
| `LeaveSpec` | A group leaving a server that does not help |
| `NewerKindSpec` | A history with a kind of key this program does not know |

## CI

- **Build + Test**: `nix develop .#ci -c just ci` (format, cabal-fmt, lint, build, test, lean, client build,
  client checks, client end-to-end suite against the server)
- **Docs**: MkDocs deployed to GitHub Pages on a push to main that changes `docs/`

## Justfile Recipes

| Recipe | Description |
|---|---|
| `build` | `cabal build all -O0` |
| `test` | `cabal test all -O0 --test-show-details=direct` |
| `format` | `fourmolu -i lib/**/*.hs server/**/*.hs test/*.hs app/*.hs` |
| `lint` | `hlint lib/ server/` |
| `cabal-fmt` | `cabal-fmt -i kelgroups.cabal` |
| `lean` | `cd lean && lake build` |
| `build-client` | `cd client && npm install && spago build` |
| `bundle-client` | bundle the group viewer; needs the packages `build-client` installs |
| `format-client` | `purs-tidy` over the client packages |
| `lint-client` | `spago build` of the client packages |
| `test-client` | `cd client && spago test -p kelgroups-client` (unit checks) |
| `e2e-client` | build and start `kelgroups-server` on a fresh database and a free port (or `$E2E_CLIENT_PORT`), check the socket on that port belongs to it, run the end-to-end suite against it, stop it |
| `e2e-client-against <url>` | run the end-to-end suite against a server at `<url>`; an empty `<url>` fails |
| `ci` | format + cabal-fmt + lint + build + test + lean + build-client + test-client + e2e-client |
| `docs` | `mkdocs build` |
| `serve` | bundle the viewer (`bundle-client`), then `cabal run kelgroups-server -O0 -- <port> <db>` |
| `restart [port] [db]` | stop every running `kelgroups-server` and `serve` again |
| `clean` | `cabal clean`, `lake clean`, and delete `client/.spago`, `client/output` and `client/node_modules` |
