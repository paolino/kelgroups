# kelgroups

Haskell server and library for groups of KERI identities. The server hosts
each member's own Key Event Log (KEL); a group action is an interaction
event in the signer's own KEL, and a group's chain is the `prev` links
between its actions. The group never stalls: what silent admins would block
can be decided by those present after a wait. The rules follow a Lean 4 model.

What a group's members write can be locked with a key that only they have: the
server sees who is a member and who signed when, not what was written
([groups only their members can read](https://paolino.github.io/kelgroups/locked-groups/)).

## Features

- **Member KELs** — inception and rotation with mandatory pre-rotation,
  the KERI rule checked on every append
  ([keri-hs](https://github.com/paolino/keri-hs)); `POST /kel`,
  `GET /kel/<prefix>` for an identity's own history
- **Two locks** — the key of a locked group is behind X25519 and ML-KEM-768,
  so that breaking one of them reads nothing
- **One identity, one group** — an inception says that its identity founds a
  group or which group it joins, and no other group takes it
  ([why](https://paolino.github.io/kelgroups/security-design/#one-identity-one-group))
- **Reading is for members** — a reader signs a challenge with a current key;
  each identity reads its own history, and only current members read a group
  and the histories in it
  ([who reads what](https://paolino.github.io/kelgroups/security-design/#who-reads-what))
- **Group actions** — `POST /actions` admits a signed interaction carrying
  one group anchor with the time it was signed: genesis, add, propose,
  approve, take back, leave, sign of presence, application data, or an admin's
  word that the group comes to this server
- **Voted changes** — removing a member, the admin role, the settings, the
  server's key and moving the group are
  decided by majority; a majority of those present decides after a wait. Among
  three or more admins, an approval by the one a removal concerns is recorded
  and not counted
- **Moving a group** — the admins vote the group to another server, where its
  members start it again from a copy that the server checks signature by
  signature ([how](https://paolino.github.io/kelgroups/moving-a-group/))
- **Elections** — with no admin present, the members present can elect one
- **The server has no say** — every action is signed by a member; the server's
  one key signs what it answers, so that a server that keeps something back can
  be shown up ([how](https://paolino.github.io/kelgroups/security-design/#trust))
- **SQLite storage** — the member KEL events and little beside them; KELs and
  chains are re-checked when the database is opened
- **Bounded for strangers** — identities in no group are limited, and after
  30 days are dropped when the server next accepts an identity event
- **Lean 4 model** — `lean/KelGroups/Sovereign`, generic KERI types from
  [keri-lean](https://github.com/paolino/keri-lean)
- **PureScript client** — signs in as a member, fetches every KEL of the group, validates each
  locally, replays the group and signs only against a refusal-free view;
  a read-only Halogen group viewer; built on [keri-purs](https://github.com/paolino/keri-purs)

## Components

| Component | Description |
|---|---|
| `lib/` | Haskell library without a database or web server: member KELs, group rules, replay, application interface |
| `server/` | Haskell library: SQLite store and WAI application |
| `app/` | `kelgroups-server` executable (WAI/Warp + SQLite) |
| `test/` | Hspec and QuickCheck invariants: rule, store and HTTP |
| `client/kelgroups-client/` | PureScript client: KEL validation, group replay, sync, signing |
| `client/kelgroups-trivial/` | Read-only group viewer (Halogen) |
| `lean/` | Lean 4 model of the rules, with their scenarios |

## Documentation

- [Group rules](https://paolino.github.io/kelgroups/group-rules/)
- [Moving a group](https://paolino.github.io/kelgroups/moving-a-group/)
- [Groups only their members can read](https://paolino.github.io/kelgroups/locked-groups/)
- [Security design](https://paolino.github.io/kelgroups/security-design/)
- [Implementation](https://paolino.github.io/kelgroups/implementation/)
- [Key export](https://paolino.github.io/kelgroups/key-export/)
- [Old roadmap](https://paolino.github.io/kelgroups/roadmap/), kept as history

## Quick start

```bash
nix develop -c just ci                  # format + lint + build + test + lean + client + e2e
nix develop -c just build-client        # before serving: installs the browser client's packages
nix develop -c just serve               # port 8080, database kelgroups.db
nix develop -c just serve 10001 my.db   # custom port and database
```

The server program by itself:

```bash
nix build '.#kelgroups:exe:kelgroups-server'
./result/bin/kelgroups-server 8080 kelgroups.db                         # for this machine
./result/bin/kelgroups-server 8080 kelgroups.db --name groups.example   # under its public name
```

It serves the group viewer from `client/kelgroups-trivial/dist` below the folder it is started
in: at the root of this repository, after `just bundle-client`.

## License

Apache-2.0
