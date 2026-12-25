# kelgroups

A Haskell server and library for **groups of KERI identities**.

The server hosts each member's own Key Event Log (KEL). A group action is an interaction event
in the signer's own KEL; a group's chain is the `prev` links between its actions, and its
membership is the replay of that chain under the [group rules](group-rules.md): admins decide
by majority, and when admins stop answering, those present can still decide after a wait. The
server holds no key: every action is signed by a member. The rules follow the Lean 4 model in
`lean/KelGroups/Sovereign`.

What a group's members write can be locked with a key that only they have: the server
sees who is a member and who signed when, not what was written. See
[Groups only their members can read](locked-groups.md).

## Who this is for

| You are | You want | Start with |
|---|---|---|
| A member or an admin of a group | to know who can change it, and what happens when people stop answering | [Group rules](group-rules.md) |
| Someone deciding whether to trust a server | to know what it can and cannot do | [Security Design](security-design.md) |
| A group that wants to leave a server | to take its history along | [Moving a group](moving-a-group.md) |
| Somebody building an application | the library, the endpoints and the client | [Implementation](implementation.md) |

```mermaid
flowchart LR
    subgraph members["Each member's device"]
        C["client<br/>holds the key,<br/>checks every history"]
    end
    subgraph host["Server, holds no key"]
        S["admits one signed<br/>action at a time"]
        D[("every member's<br/>history")]
    end
    C -->|"signed action"| S
    S --> D
    D -->|"one's own history;<br/>a group, to its members"| C
```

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
- [Old roadmap](roadmap.md) — an earlier design, kept as history
