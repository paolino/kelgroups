# kelgroups

A Haskell server and library for **groups of KERI identities**.

The server hosts each member's own Key Event Log (KEL). A group action is an interaction event
in the signer's own KEL; a group's chain is the `prev` links between its actions, and its
membership is the replay of that chain under the [group rules](group-rules.md): admins decide
by majority, and when admins stop answering, those present can still decide after a wait. The
server holds no key: every action is signed by a member. The rules follow the Lean 4 model in
`lean/KelGroups/Sovereign`.

## Packages

| Package | Language | Role |
|---|---|---|
| `kelgroups` | Haskell | Member KELs, group rules and replay; store and WAI application |
| `kelgroups-server` | Haskell | Executable: `kelgroups-server <port> <db> [--name <host[:port]>]...` |
| `kelgroups-client` | PureScript | Client: KEL validation, group replay, sync and signing against the server |
| `kelgroups-trivial` | PureScript | Read-only group viewer (Halogen) |

## Dependencies

| Dependency | Language | Provides |
|---|---|---|
| [keri-hs](https://github.com/paolino/keri-hs) | Haskell | KERI events, CESR encoding, Ed25519 crypto, KEL primitives |
| [keri-purs](https://github.com/paolino/keri-purs) | PureScript | KERI events, CESR encoding, Ed25519 crypto, KEL replay |
| [keri-lean](https://github.com/paolino/keri-lean) | Lean 4 | Generic KERI types (`Digest`, `SAID`, `Key`, `KELEvent`, `hashChainValid`) |

## Documentation

- [Group Rules](group-rules.md) — who can change a group, and what happens when people stop answering
- [Moving a group](moving-a-group.md) — how a group leaves a server, and how it goes on at another
- [Security Design](security-design.md) — what the server can and cannot do, what members sign, key loss and theft
- [Implementation](implementation.md) — modules, member KELs, group actions, membership, store, endpoints
- [Key Export](key-export.md) — member keys as JWK
- [Roadmap](roadmap.md)
