# Changelog

## 1.0.0 (2027-01-02)


### ⚠ BREAKING CHANGES

* an application is told the time of the action it judges
* a server a group left refuses a copy that lacks part of the group
* **lean:** a server a group left takes only a copy with all it holds, and keeps saying where it went
* the browser client reads a group's coming and a server that waits
* a server given a copy waits for the admins to say the group comes
* keep the checks of changes of key that came out right
* what can be checked is checked before it is called newer
* **lean:** no other copy once somebody has signed to come here
* bind each copy to its place and member, and check the key written
* put the group key behind X25519 and ML-KEM-768
* **vote:** a ballot cast keeps counting when whoever cast it goes silent
* a newcomer finds room, and who was removed adds only so much
* refuse numbers longer than KERI programs read
* refuse events that KERI programs would write otherwise
* write key replacements that KERI programs accept
* ValidatedKel has a home and an introduction, Rules.admit takes each identity's home and the group, and a group's id is no longer its genesis digest.
* leave, leftGroup and Departure are gone; act the Leave payload. Submission has Unknown, and taken asks the history again.
* an identity takes part in one group
* httpTransport takes a Reader; Transport.getKel takes the group and Transport has getOwnKel.
* **lean:** an identity takes part in one group
* kelApp takes an Access; GET /groups and GET /kel need a session; a group's histories are under /groups/<gid>/kel/<prefix>; kelgroups-server takes its public names with --name.
* the client leaves the admin concerned out of their own removal
* the server leaves the admin concerned out of their own removal
* **lean:** the admin concerned has no say on their own removal
* **client:** replay and sign a group that never stalls
* the action format changed. A database holding group actions without a time is refused when opened; there is no migration. The PureScript client still writes the old format.
* **lean:** model a group that never stalls
* client sync against the server, replacing the L1/L2 client
* remove the L1/L2 group path
* remove the server identity

### Features

* a change of the group's key is checked once by each reader ([2b233ec](https://github.com/paolino/kelgroups/commit/2b233ecb370a62ad27df2c09173b9554aa6b7173))
* a client replays groups that have a key, and their page ([c32ed86](https://github.com/paolino/kelgroups/commit/c32ed86c520600fc3c9e75b900ed2c58f6d3efa2))
* a device takes nothing that lacks a change of key it had read ([f57c145](https://github.com/paolino/kelgroups/commit/f57c1456ee9717eec72cd295723bc0e341b21ae0))
* a device takes nothing that lacks a change of key it had read ([1aabddc](https://github.com/paolino/kelgroups/commit/1aabddc080814b86d08d64f23b23362566182cd2))
* a group can go to another server ([d26b778](https://github.com/paolino/kelgroups/commit/d26b7781529af34c399f6931a8d7b6c0bf70e9f0))
* a group goes back only when more than half of its admins say so ([fc562a0](https://github.com/paolino/kelgroups/commit/fc562a0a861d379eb18ad02cf2494cc3bca7c2fc))
* a group goes back only when more than half of its admins say so ([339da6b](https://github.com/paolino/kelgroups/commit/339da6bef219d1696fa20fcfb882ad9845ca1479))
* a group goes on from a checkpoint ([3b9f6ba](https://github.com/paolino/kelgroups/commit/3b9f6ba88d1f7fe60524d98773ccb20dd5111050))
* a group goes on from a checkpoint ([f269155](https://github.com/paolino/kelgroups/commit/f26915544fee6f130dd2af6676a357c390243f2c))
* a history can be read in pieces ([4684c33](https://github.com/paolino/kelgroups/commit/4684c33811d7704e966cf0f2deb860e85fb5ec37))
* a history can be read in pieces ([287eae4](https://github.com/paolino/kelgroups/commit/287eae4f657a41ca4b70a9ae7e35eb9bd9fd3239))
* a member downloads the group and starts it where the admins moved it ([53e1758](https://github.com/paolino/kelgroups/commit/53e1758b3a909d19302712d735d71814140f2a1b))
* a newcomer knows which admins have signed for the keys they received ([52d0943](https://github.com/paolino/kelgroups/commit/52d0943d23906199c18fff8609232715491edc17))
* a newcomer knows which admins have signed for the keys they received ([e57f3b5](https://github.com/paolino/kelgroups/commit/e57f3b54bb3d55105fd88752a0c8fd49b82953af))
* a proposer takes back their open proposal ([3b465f4](https://github.com/paolino/kelgroups/commit/3b465f454bab6173090f5dfbb739ee5cb38ca9cf))
* a reading goes on from one's own checkpoint and still tells who signed for one's keys ([82617dd](https://github.com/paolino/kelgroups/commit/82617dd19f71bd03c73495eaf437057031c6b665))
* a separate identity in each group ([9096d30](https://github.com/paolino/kelgroups/commit/9096d300ac2cce6120cb2cf027ad00eccb4f726b))
* a server a group left refuses a copy that lacks part of the group ([bcf611c](https://github.com/paolino/kelgroups/commit/bcf611c8a00904a058b95e051a6a8a6918f003e4))
* a server given a copy waits for the admins to say the group comes ([ec26deb](https://github.com/paolino/kelgroups/commit/ec26debaa5f5838a71ded07c5de91088029a8ba0))
* add Ed25519 signature verification and CESR key validation ([e397438](https://github.com/paolino/kelgroups/commit/e397438a8f81c05b08ada58aabc62b4ebe25dfe0))
* add KEL state machine transitions and preservation proofs ([f4a99b4](https://github.com/paolino/kelgroups/commit/f4a99b4c0fda4c57c39b2c351c9552809d8f3a7b))
* add L1Valid lifecycle theorems ([4f12ff8](https://github.com/paolino/kelgroups/commit/4f12ff847aff9adcfcbcb0bc71268c01731b074a))
* add nix docker image builder ([a2c556c](https://github.com/paolino/kelgroups/commit/a2c556cd178d365da00149362651ed4bfb1a00e6))
* admit group genesis and actions ([9e2fa34](https://github.com/paolino/kelgroups/commit/9e2fa34ad581ddf43e3c462f263835fe35a76260))
* adopt keri-hs KEL format for hash-chained event storage ([03c4069](https://github.com/paolino/kelgroups/commit/03c40692a16796aff8053dbf4802fd1272e86322)), closes [#13](https://github.com/paolino/kelgroups/issues/13)
* an admin reads the key of whoever asks to join, to lock the group's for them ([7366551](https://github.com/paolino/kelgroups/commit/7366551aad06298789919d067e89c5f19c7197a6))
* an application is told the time of the action it judges ([d27fccb](https://github.com/paolino/kelgroups/commit/d27fccb17c23632649bc900ecd48fe09510d0cf9))
* an identity takes part in one group ([748f41b](https://github.com/paolino/kelgroups/commit/748f41b5bce900b0a8c82694802f7294d5b7f8c1))
* client sync against the server, replacing the L1/L2 client ([d614a74](https://github.com/paolino/kelgroups/commit/d614a74c2db3b7f1c793fbefea7aba52b01cee3f))
* client validation, replay and fold of the group ([1960656](https://github.com/paolino/kelgroups/commit/1960656b42bc6954ff07256465bb5a838373a0db))
* **client:** a proposer takes back their open proposal ([df80f93](https://github.com/paolino/kelgroups/commit/df80f93422ba8276acbf2436d42fab8bafab1fb5))
* **client:** check the word of the server against the key the group accepted ([25e2c0e](https://github.com/paolino/kelgroups/commit/25e2c0e40db0c3075f8c16f0f754e4518278b44e))
* **client:** member key export/import as JWK ([c5457c7](https://github.com/paolino/kelgroups/commit/c5457c7afefe99eafc97f12fdb9f5d3536a5ab04))
* **client:** replay and sign a group that never stalls ([e3f14a1](https://github.com/paolino/kelgroups/commit/e3f14a1e18ccf2c1a711ea99a02f0e1b66a866f8))
* **client:** the browser reads a copy of a group and starts it where it moved ([9472d1c](https://github.com/paolino/kelgroups/commit/9472d1cbeef0893ed2058b554a0591076e235672))
* core membership actions and admin rules ([12c2138](https://github.com/paolino/kelgroups/commit/12c21384020c0aa72464041b7668690a33609f48))
* Ed25519 private key export/import as JWK (RFC 7517/8037) ([368b596](https://github.com/paolino/kelgroups/commit/368b596fef0b6d393c2ac7afc631d236c55d86d1))
* Ed25519 private key export/import as JWK (RFC 7517/8037) ([937a8ea](https://github.com/paolino/kelgroups/commit/937a8ea231e54018aed5ecb65ab57d5c5f962b0e))
* email on members, Admin role split, server access control ([7fa7720](https://github.com/paolino/kelgroups/commit/7fa77204ffaf5f54504f46dfd7f9ab9b163fa423))
* group genesis and atomic action admission ([77b302b](https://github.com/paolino/kelgroups/commit/77b302b7a4f81d072c6a3f2fc726ccf053a7790c))
* group index and KEL suffix read endpoints ([719481c](https://github.com/paolino/kelgroups/commit/719481c4cd3db447d49abcd60e1977d8596cc079))
* groups whose content only the members read, and rules with a version ([312ef8a](https://github.com/paolino/kelgroups/commit/312ef8afe982002edfc5f149120212c1c9eea7e6))
* groups whose content only their members can read ([4650595](https://github.com/paolino/kelgroups/commit/4650595201d697bfff9761ee119e069f19a373c5))
* Haskell library skeleton with base group management types ([b231599](https://github.com/paolino/kelgroups/commit/b2315992fd2991d68474ab3069bf6c7416866ae5))
* host member KELs with KERI validation on append ([a45507a](https://github.com/paolino/kelgroups/commit/a45507a268eb1bd7431eaf99374129cc331f317e))
* HTTP server with WAI, JSON serialization, and SSE ([d669c31](https://github.com/paolino/kelgroups/commit/d669c319d74bb4240f16e4a003255f24796150ef))
* initial repo with design doc and MkDocs setup ([2d606e2](https://github.com/paolino/kelgroups/commit/2d606e280dbfe798424b34b95732530b37c7e7fd))
* keep the checks of changes of key that came out right ([665c5d4](https://github.com/paolino/kelgroups/commit/665c5d4124f6be1b2d4ded9e83f530a4fa2ee030))
* Lean 4 formalization of group invariants ([1936554](https://github.com/paolino/kelgroups/commit/1936554eb026b813b03d416bbd3bcb130a4be319))
* Lean 4 state machine transitions and invariant preservation proofs ([0acf11c](https://github.com/paolino/kelgroups/commit/0acf11cff9e8d7f535b43de2fd9e8b31595e6b3f))
* Lean validation/fold proofs and QC properties ([b11974d](https://github.com/paolino/kelgroups/commit/b11974db4586bc170aefe51924fd7cd613aa0721))
* **lean:** a complete copy starts the very same group ([84786bd](https://github.com/paolino/kelgroups/commit/84786bd738ad1bc17f483f9d05fe76f58618229f))
* **lean:** a group goes on from a checkpoint without the history before ([beef536](https://github.com/paolino/kelgroups/commit/beef536e7c2447e42c08e8df4f7b95a5f60b0538))
* **lean:** a group goes on from a checkpoint, without the history before it ([ea8f774](https://github.com/paolino/kelgroups/commit/ea8f7740cf899f8da990aeb482329c8c4c432f66))
* **lean:** a group leaves a server that does not help, proved ([32bfcf6](https://github.com/paolino/kelgroups/commit/32bfcf674d3f901557abd468ea02fa8bb3a4e64b))
* **lean:** a group's members can move to another kind of key by ordinary key changes ([4048631](https://github.com/paolino/kelgroups/commit/4048631d239ba81d283d3d6dbd8d7267a6785764))
* **lean:** a proposer takes back their open proposal ([feb3140](https://github.com/paolino/kelgroups/commit/feb314061e76accd19719212eccacfb26f6b603d))
* **lean:** a server a group left takes only a copy with all it holds, and keeps saying where it went ([2948c95](https://github.com/paolino/kelgroups/commit/2948c9547c5ffe96034cbab2dcb6998f8abd6bc3))
* **lean:** a server given a checkpoint and what came since has the group ([07ef30f](https://github.com/paolino/kelgroups/commit/07ef30ff12bdafd21c3e4752945dbd6f9a27368c))
* **lean:** a server signs its answers, with a key the group accepts ([7df1243](https://github.com/paolino/kelgroups/commit/7df124355017eef7158e3fc8a31c7963e7fedd55))
* **lean:** an identity takes part in one group ([e2686a0](https://github.com/paolino/kelgroups/commit/e2686a0bddb54cde4ce96d9a15a1ce00cd7fb528))
* **lean:** an ordered list stays on the disk line by line ([f39adeb](https://github.com/paolino/kelgroups/commit/f39adebb96dd131bdae1e891c78a072d338868be))
* **lean:** key changes, new identities and founding under the group's own rules by version ([b1845fd](https://github.com/paolino/kelgroups/commit/b1845fd18524895d4d28f1cd7af1a9e098d04861))
* **lean:** model a group that never stalls ([fc70c5c](https://github.com/paolino/kelgroups/commit/fc70c5c1f5c0858d3d7db2da06b5b850f3cad6b7))
* **lean:** model sovereign admission, group chain and membership ([f3ce857](https://github.com/paolino/kelgroups/commit/f3ce857622fc5fe584f7eb46abb8e2210b91f500))
* **lean:** model sovereign admission, group chain and membership ([ca3de87](https://github.com/paolino/kelgroups/commit/ca3de8769a0d0755af8a793cb81e7aaf4b1adff7))
* **lean:** no other copy once somebody has signed to come here ([6dbc5f2](https://github.com/paolino/kelgroups/commit/6dbc5f23f61b18a2989d8d74b74769edfdce6fbf))
* **lean:** no question about the place stays open after arrival ([50d0907](https://github.com/paolino/kelgroups/commit/50d0907f96384a63b4a89f359768e1ffec4d693b))
* **lean:** prove a majority is at least half and a standing deadline is kept ([1c8f9a7](https://github.com/paolino/kelgroups/commit/1c8f9a79060a1e2d0962fa9e0a13dedfd2f12492))
* **lean:** prove a member can always reach a present admin ([b722cc2](https://github.com/paolino/kelgroups/commit/b722cc2482af3320e9b57277c5b3f23c23741a20))
* **lean:** prove no decision passes on fewer approvals than its majority ([b3da9e6](https://github.com/paolino/kelgroups/commit/b3da9e683612db6f7a7ea5c397d49c7d57617001))
* **lean:** prove nobody lapses early in a recorded history ([17a5279](https://github.com/paolino/kelgroups/commit/17a527963c7d474171a110b00ab95ab0164982de))
* **lean:** prove replaying a history gives one answer ([93a0e6b](https://github.com/paolino/kelgroups/commit/93a0e6b1e47a2885c166e42d94cfcf209805069d))
* **lean:** prove the invariants of a group that never stalls ([de2e9e9](https://github.com/paolino/kelgroups/commit/de2e9e909168ab96077ce847678edbdf5ee37e7f))
* **lean:** prove what a member of the group can count on ([ff05eb5](https://github.com/paolino/kelgroups/commit/ff05eb5e16474cfbcea808ad894a7ad904455a9b))
* **lean:** prove what the group rules promise ([9299637](https://github.com/paolino/kelgroups/commit/9299637781c07c950e57a025291bf40a57330629))
* **lean:** restate the earlier theorems for a group that never stalls ([edd39f4](https://github.com/paolino/kelgroups/commit/edd39f49817dcbe35a821fa5edfd3dc5af752d05))
* **lean:** the admin concerned has no say on their own removal ([095627a](https://github.com/paolino/kelgroups/commit/095627a6e6fa4f9235a560c5949c36803d02878a))
* **lean:** the admins move a group to another server ([abcc5c7](https://github.com/paolino/kelgroups/commit/abcc5c7db9bd97ba8a0d9a7c2e0604ee640d8ed9))
* **lean:** the decision that changes the key is one of this group, on its way from what was recorded ([0af3592](https://github.com/paolino/kelgroups/commit/0af359204a92f4386f485bc143f2f87021baddcc))
* **lean:** the group's own rules by version, for the server too ([6368110](https://github.com/paolino/kelgroups/commit/63681104081f8004111c833463e8842ecf0a337a))
* **lean:** the version of the application's rules is a voted setting that does not go back ([01ee47e](https://github.com/paolino/kelgroups/commit/01ee47e415cff00a7070174a648392a67a29d04f))
* **lean:** two answers of one key that do not go together prove it, and only a decision changes the key ([65d57a6](https://github.com/paolino/kelgroups/commit/65d57a6b5a4e447180e86f71b605125003872f79))
* **lean:** two tabs that write on one disk leave a state of the model ([99a8f4f](https://github.com/paolino/kelgroups/commit/99a8f4ff5b8821a11c5a910813f04e70bc4ee1b1))
* **lean:** what a group has come to can stay on the disk ([1db50bf](https://github.com/paolino/kelgroups/commit/1db50bf734280186ca4c0a943a822c78c0d7e5bb))
* **lean:** what arriving does is stated and shown; guide says what no rule prevents ([426a3d3](https://github.com/paolino/kelgroups/commit/426a3d3e39c53776467b2304c6f101af795a1bd9))
* **lean:** when an action has to bring a new key, and what an honest member writes ([6379fce](https://github.com/paolino/kelgroups/commit/6379fceb180858104fb31376020db37bd347b8aa))
* limit what a server keeps of identities in no group ([92f45b7](https://github.com/paolino/kelgroups/commit/92f45b71bc1e76d844b4246aad95d8ca572b8c0a))
* lock texts with a group's key, the same in the server's language and the browser ([8b17535](https://github.com/paolino/kelgroups/commit/8b175354984fc792820a94a35ff60411bc500674))
* **model:** the running key is in the build and in the check of what is assumed ([b927206](https://github.com/paolino/kelgroups/commit/b9272068fa6932faadea07b8d1fd91a8cebedfdf))
* **model:** the running key of a group ([fa815a4](https://github.com/paolino/kelgroups/commit/fa815a4249dc121dd5266931aa0d14aac5db3b80))
* **model:** what is not valid is recorded, counts for nothing and stops nobody ([91775d2](https://github.com/paolino/kelgroups/commit/91775d201d7acf7053e0969df0be9aa3c93cc6b2))
* PureScript client with QuickCheck property tests ([97c1aba](https://github.com/paolino/kelgroups/commit/97c1aba799dc166380b0624393c58b3345b31f0f))
* put the group key behind X25519 and ML-KEM-768 ([b57cdc0](https://github.com/paolino/kelgroups/commit/b57cdc07468e31cc464243f23c5758efc000be18)), closes [#80](https://github.com/paolino/kelgroups/issues/80)
* read a locked group from the histories a server gives, at any time ([a529571](https://github.com/paolino/kelgroups/commit/a5295716c76f6072465a084c713231a130a6a310))
* remove the L1/L2 group path ([729d497](https://github.com/paolino/kelgroups/commit/729d497f4daec1149aca20b8194cd530a226e8a5))
* remove the server identity ([147f825](https://github.com/paolino/kelgroups/commit/147f825ef5bd9b755252e8eaee5859d42c66492a))
* say which members are present ([1170d8d](https://github.com/paolino/kelgroups/commit/1170d8d51da5486172a0287cef7996b7db41ba23))
* say which members are present ([571a313](https://github.com/paolino/kelgroups/commit/571a313047e4633576626dd32868c4243aa6dcd9))
* say who may still approve a proposal ([25716bf](https://github.com/paolino/kelgroups/commit/25716bf579c7495f0e86ff9c1dece9a433abd735))
* serve a group that never stalls ([7e02386](https://github.com/paolino/kelgroups/commit/7e023861f736f39b19dfda7a9f076ef51c43dd03))
* server identity and L1 inception (Step 6) ([e31a8b8](https://github.com/paolino/kelgroups/commit/e31a8b8001b06b71203699d50a23fb1421170638))
* server identity export-key/import-key commands ([28a02b9](https://github.com/paolino/kelgroups/commit/28a02b996858fdefbd9e02dc5b469018eb1959d5))
* SQLite-backed KEL store with random access ([0a8ac64](https://github.com/paolino/kelgroups/commit/0a8ac64a8704e6407385afcb71d7373bd75ca8d0))
* strangers cannot fill the server with identities ([f380a2f](https://github.com/paolino/kelgroups/commit/f380a2fd38ad7462ffcf2d4bf14162cecc4cc4de))
* the browser client reads a group's coming and a server that waits ([f13c7f4](https://github.com/paolino/kelgroups/commit/f13c7f41e51cb0de7d3c96ce31e3e3f8d42ea33d))
* the client holds an identity to one group ([c56c5d9](https://github.com/paolino/kelgroups/commit/c56c5d9f38b14322897805941c560cbfa815a071))
* the client leaves the admin concerned out of their own removal ([277b814](https://github.com/paolino/kelgroups/commit/277b814246fca6c11f0259fff8ddff5b8e37f0c6))
* the client refuses a history of a newer kind of key as that ([387e166](https://github.com/paolino/kelgroups/commit/387e1666deceda037e7ebefef3b86af27d4dbfc0))
* the client signs in to read a group ([026b86e](https://github.com/paolino/kelgroups/commit/026b86ed87e88a79ae2b890035fe2932698ab596))
* the history stays the proof, and a checkpoint is held out beside it ([d7b2659](https://github.com/paolino/kelgroups/commit/d7b26592f7471bf4fcbcda8f92a7e3276374c887))
* the history stays the proof, and a checkpoint is held out beside it ([8bd747b](https://github.com/paolino/kelgroups/commit/8bd747bc625698f685973fb1fe2268c264ea335c))
* the server leaves the admin concerned out of their own removal ([f1635ad](https://github.com/paolino/kelgroups/commit/f1635ad572d4d45ee2e0ecd89b7894343c88e3ff))
* the server lets a moved group go and starts one from its copy ([f2859f1](https://github.com/paolino/kelgroups/commit/f2859f1073e088cb1a74ec0095d84a6321dcecb1))
* the server lets only members read a group ([fb12787](https://github.com/paolino/kelgroups/commit/fb127870598c200d3f43f77bf623ab137d481d2b))
* the server refuses a history of a newer kind of key as that ([8c4a4e4](https://github.com/paolino/kelgroups/commit/8c4a4e4e5f16fad8314ca6212a22d93e801fc353))
* the server signs what it says, with a key the group accepted ([0de546b](https://github.com/paolino/kelgroups/commit/0de546bebb49018ad70efa82b82f4165b1a9a149))
* the server works from the disk, not from histories in memory ([45118c4](https://github.com/paolino/kelgroups/commit/45118c41213954ba3b3761f59c6919afaa6ecd5d))
* vote machine over the sovereign roster ([abe3648](https://github.com/paolino/kelgroups/commit/abe36481137aa0635c8415962603a0f1e2163193))
* vote machine over the sovereign roster ([a363586](https://github.com/paolino/kelgroups/commit/a363586d1fe1f87898bf1e1488901cbe5e61a007))
* **vote:** a ballot cast keeps counting when whoever cast it goes silent ([f927290](https://github.com/paolino/kelgroups/commit/f9272907b1fcf45170e00a4d7da6f852adf11cc8))
* **vote:** declare the Vote substrate vocabulary and state types ([#35](https://github.com/paolino/kelgroups/issues/35)) ([9762ad4](https://github.com/paolino/kelgroups/commit/9762ad4db50f370348ea71abd44f7e969349d4b4))
* whoever made a proposal can take it back ([f2032c5](https://github.com/paolino/kelgroups/commit/f2032c5df71c3f4f65192520b4fe25ead38a54be))


### Bug Fixes

* a group is founded once, also in a database that is opened ([dc688fa](https://github.com/paolino/kelgroups/commit/dc688faf68dbda0f98ea2f3e04ec3957561620bb))
* a made-up checkpoint is refused before its signatures are counted ([6009059](https://github.com/paolino/kelgroups/commit/6009059a63cad9dadf2daebd3edd08d84f305233))
* a newcomer finds room, and who was removed adds only so much ([c1af0f4](https://github.com/paolino/kelgroups/commit/c1af0f405c74c7ecca5c4fa11498f4a6be9ddd87))
* a newcomer told wrong is put right, no member's key stops the others, and a move that waited is recorded ([b5a9e0d](https://github.com/paolino/kelgroups/commit/b5a9e0df9f1af7b7472d3eefb8506b4b9ee99ac1))
* a server and a program take no vote for rules they have not ([609a272](https://github.com/paolino/kelgroups/commit/609a2727bdecbda3ef21f31c93d6265d94d571d2))
* a server and a program take no vote for rules they have not ([c0b75dd](https://github.com/paolino/kelgroups/commit/c0b75ddb5afd691ca43c95ca92d8444591041ea4))
* an answer has the time it was decided at, also after a restart ([81aa7ab](https://github.com/paolino/kelgroups/commit/81aa7ab4118fa25939b31dc337f64a412a430ca6))
* bind each copy to its place and member, and check the key written ([9f5c78c](https://github.com/paolino/kelgroups/commit/9f5c78c67d63492b97144d01a66508458c5fb975)), closes [#80](https://github.com/paolino/kelgroups/issues/80)
* bump haskell.nix pin past appendContext breakage ([f44bf57](https://github.com/paolino/kelgroups/commit/f44bf57c7aa428b0ea8610f1021431f6bc48b432))
* **client:** keep the server's bytes and integers ([4d298a9](https://github.com/paolino/kelgroups/commit/4d298a95a9e1ffcbab76f7b77c7bb7bf1b25ed0c))
* **client:** membership is refused before the time, as at the server ([a2f8e96](https://github.com/paolino/kelgroups/commit/a2f8e96b3e93da359ad32f9f764b0d8f01ddb481))
* **client:** take only keys and signatures that need the secret ([4272397](https://github.com/paolino/kelgroups/commit/4272397c8b3e2dd6661a52f1f5b0a1354ed59c2f))
* forget identities that wait too long, whatever room is left ([e718d85](https://github.com/paolino/kelgroups/commit/e718d8521940da9f1f9561415534a53aed03ef32))
* import foldl' so that GHC 9.8 and 9.12 compile without warnings ([c443d5e](https://github.com/paolino/kelgroups/commit/c443d5e40dc0aa1bda626b9373acacde4ced425a))
* **lean:** a server a group left asks for every recorded action, not every key change ([cb13478](https://github.com/paolino/kelgroups/commit/cb134781ad085103bcd9e09da9123d73c6ad66f4))
* **lean:** cancel elections on any admin signature and drop stale approvals ([ead13cd](https://github.com/paolino/kelgroups/commit/ead13cd9b99d9445569cf493d8e21f27935e17f0))
* **lean:** keys are judged where the signed histories say, not when they arrive ([59dc4c3](https://github.com/paolino/kelgroups/commit/59dc4c3a2bb83ad701b8d18b6c9c3cc79ee758d2))
* **lean:** nobody can lock themselves out by changing key before a vote ([c4a2e6b](https://github.com/paolino/kelgroups/commit/c4a2e6b4ff44dc5a0b0dc4d25367e38f0d7b305d))
* only the server's own answer says an action was not taken ([3c9a468](https://github.com/paolino/kelgroups/commit/3c9a4683a701bc556b2cabb61626e1c7bd3f54fb))
* PureScript unused imports and missing email params in tests ([df9ca34](https://github.com/paolino/kelgroups/commit/df9ca34a7ced7930276a4866b9d51203e86526e0))
* refuse events that KERI programs would write otherwise ([3842071](https://github.com/paolino/kelgroups/commit/3842071f3353ccac1f495cc3f26efa3845b99316))
* refuse numbers longer than KERI programs read ([9ce08ca](https://github.com/paolino/kelgroups/commit/9ce08caace6e74edbd9e7dd1aadf83c0cc51c09e))
* **server:** a clock that was ahead and is put right stops no sign-in ([da4dd33](https://github.com/paolino/kelgroups/commit/da4dd33b6010997f11fa536282883835d8ea300a))
* **server:** a used challenge stays used when the clock is put back ([627dee8](https://github.com/paolino/kelgroups/commit/627dee8dcd22491a19c6c4b751449d6dff332830))
* **server:** a write waits for whoever is reading the database file ([0cf6563](https://github.com/paolino/kelgroups/commit/0cf656365df55b0cc7cb66d6472e7f91da4fd569))
* **server:** a write waits for whoever is reading the database file ([2e96d2a](https://github.com/paolino/kelgroups/commit/2e96d2adbe2faf87daafcd980953610a61ef68c4))
* **server:** an admin made one by the passing of time can let somebody in ([084b51d](https://github.com/paolino/kelgroups/commit/084b51d77e58fd515675ba1e515076ec7c299593))
* **server:** an admin made one by the passing of time can let somebody in ([64caab6](https://github.com/paolino/kelgroups/commit/64caab615e3b50010c4a1da1c93a1bd6c6a2ad4d))
* **server:** strangers cannot keep the members from signing in ([a3ed472](https://github.com/paolino/kelgroups/commit/a3ed472707af42fbb8fbebf6c6ef0ef18a91cfb0))
* **server:** strangers cannot keep the members from signing in ([ca45e5d](https://github.com/paolino/kelgroups/commit/ca45e5d4982a8887c0831720cb6f50923d91c27d))
* **server:** who is in a group is judged by the clock in every answer ([d509681](https://github.com/paolino/kelgroups/commit/d509681594aa3ba610571a04db7b000090e96e61))
* take back a group whose member changed their key on the server it left ([a8d2bb5](https://github.com/paolino/kelgroups/commit/a8d2bb58c766aaec6498a7a4058d65c5cb38d996))
* take only keys and signatures that need the secret ([bc97c49](https://github.com/paolino/kelgroups/commit/bc97c49f5b425edd09e3f818d5494b307689b1c9))
* take only keys and signatures that need the secret ([60c7358](https://github.com/paolino/kelgroups/commit/60c735838b1d3cda964deceedc6a444378f98d67))
* the formatting command reaches every Haskell file ([8b39f68](https://github.com/paolino/kelgroups/commit/8b39f68bcc4f5431f6787064622b8b33a5441ffe))
* the formatting command reaches every Haskell file ([b1dbcc2](https://github.com/paolino/kelgroups/commit/b1dbcc2da56a75cf9deb3b69c634eccb5e793ac0))
* the kind is told right after the signatures, and hides no fault ([62bd07f](https://github.com/paolino/kelgroups/commit/62bd07f7e8ea0097c0293a523373ff2a89dc5e31))
* the signer's history decides what became of an action ([1c42d6d](https://github.com/paolino/kelgroups/commit/1c42d6db3ae9eb23ecde6cf3e0ace92edc89e8d0))
* the small app names a vote to move ([cf7d240](https://github.com/paolino/kelgroups/commit/cf7d240705327b504eb9975da96aa7f24747480e))
* what can be checked is checked before it is called newer ([4d757fa](https://github.com/paolino/kelgroups/commit/4d757fa836a5171c3f1a7d2064dc944b41b241b8))
* what is locked can be opened in a program compiled to WebAssembly ([370ca73](https://github.com/paolino/kelgroups/commit/370ca73fc3079ae618d7f0150bf7529f185ca381))
* who is an admin is looked up in a set ([1eea95f](https://github.com/paolino/kelgroups/commit/1eea95f5c6d6c5dda9613448e4a6a0e772a9d39e))
* write key replacements that KERI programs accept ([59ab0ac](https://github.com/paolino/kelgroups/commit/59ab0acbf07399b5c7723f5e9ac5ac4596aa5732))


### Performance Improvements

* a new key costs one slow step for all the members, not two for each ([4efe768](https://github.com/paolino/kelgroups/commit/4efe7689395acd3a9e7def67eb6dcf0ebbd6432a))
