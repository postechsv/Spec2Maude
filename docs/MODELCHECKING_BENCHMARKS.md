# Model-checking benchmarks

This file describes the benchmark set chosen to evaluate model checking of real
Wasm programs with Spec2Maude (decided 2026-12-03). Each program is compiled to
Wasm and translated to Maude by `wasm2maude`. Only the host imports and the
environment are written in Maude. The goal is to reproduce known
order-dependent bugs (the buggy version gives a counterexample, the fixed
version passes) and to check additional safety and liveness properties within
stated bounds.

Status: every result obtained so far is **preliminary** (see
[Result status](#result-status)). Nothing below counts as a PASS until it is
rerun under the conditions in that section.

## Method

```
program source (C, Rust)
  + harness (exports the library API, routes callbacks to env imports)
  --compiler--> one Wasm module
  --wasm2maude--> Maude term (SpecTec-derived Wasm semantics)
  + host imports in Maude (send, persist, rand, WASI, ic0, ...)
  + environment rules in Maude (deliver, drop, partition, tick, client)
  --Maude search / LTL modelCheck--> counterexample or bounded pass
```

- **Nodes.** A distributed system of n nodes is n instances of the same
  module in one Maude state, each with its own memory. Example:
  `world(node(1, ...) & node(2, ...) & node(3, ...) & msg(...))`.
- **Nondeterminism.** One exported handler runs deterministically, apart from
  the choices the Wasm specification itself leaves open. The search branches on
  environment choices: which message is delivered next, drops, partitions,
  timer ticks, client requests, and import results such as `rand`.
- **Harness rules.**
  - A harness only exposes API entry points and connects callbacks to imports.
  - It must not script the bug path.
  - The buggy and the fixed version use the same harness.
  - Harnesses are published with the results.
  - Any scripted order (`--seq`, `--replay`) is reported as a restriction of
    the search, never as the default.
- **Libc.** C programs link the real **wasi-libc**. The hand-written
  `modelchecking/raft/harness/libc.c` must not be used for reported results:
  it has a bump `malloc`, a no-op `free` and an empty `snprintf`.
- **Properties.**
  - Safety (`[] ~bad`) uses Maude `search` for a bad state.
  - Liveness and nested temporal properties use LTL `modelCheck` with explicit
    fairness or environment assumptions.
  - Every claim states its bounds: nodes, ticks, drops, partitions, requests.

## Benchmark set

Decided 2026-12-03, replacing the 2026-12-02 list. A benchmark counts as confirmed only when the
buggy version gives a counterexample and the fixed version's search completes without one.

| Domain | Program | Language | Deployed as Wasm? |
|---|---|---|---|
| CRDT | yrs (y-crdt) | Rust | also: npm `ywasm` (about 8 K downloads a week); mostly used as a native crate |
| CRDT | automerge | Rust | yes: npm `@automerge/automerge` is backed by `automerge_wasm_bg.wasm` |
| CRDT | loro | Rust | yes: npm `loro-crdt` ships `loro_wasm_bg.wasm` |
| TEE | KMGK Gatekeeper TA (linaro-swg/kmgk) | C | no: compiled to Wasm for the check |
| TEE | MQT-TZ hot-cache TA (tee-formal-analysis, FASE'24) | C | no: compiled to Wasm for the check |

The claim covers C and Rust programs compiled to Wasm and checked under the SpecTec-derived
semantics; for automerge and loro the Wasm build is also the main deployed form. Raft is added
later as a case study (see [Raft after POR](#raft-after-por)).

### CRDT

Setup: one replica = one Wasm instance of the library plus a harness (`modelchecking/crdt/rust/`)
that broadcasts each local update and applies received ones. Messages are delivered in any order
(no FIFO), without loss or duplication. Edits come from the issue or the fix's test; for #774 and
#779 each node runs its own edits in a fixed order (`raft/ordered-clients.maude`) and everything
else interleaves. Each handler reports `obs(1, text length)` and `obs(3, 1 if updates are pending)`
(automerge: `obs(1, length)`, `obs(2, changes)`; loro: `obs(3, 1 if state and oplog diverge)`).

Properties (safety, checked with `search` at the quiescent states, after every message has been
delivered and every edit made):

| Property | Meaning | Maude condition |
|---|---|---|
| C1 no stuck update | no replica keeps an update it cannot integrate | every node `O3 == 0` |
| C2 no lost edit | every edit is in every replica | every node's text length = total length of the edits |
| C3 convergence | all replicas have the same content | all replicas' texts equal (planned: an `obs` of a text hash) |

| Benchmark | Bug → fix | Scenario | Property | Bug | Fix |
|---|---|---|---|---|---|
| yrs #670 | v0.28.0 → `b2762db` (PR #739) | 2 nodes; node 1 makes 3 edits in one handler | C1 at node 2 | cex, 13 states, 43 s | no cex, 17 states, 63 s |
| automerge #595 | `8972e35` → `0335978` (PR #599) | 2 nodes; 3 changes; node 2 may reload (save + load) | C2 at node 2 | cex, 47 states, 507 s | no cex, 67 states, 742 s |
| loro #1215 | `1cd9636a` → `62fb36f9` (PR #1281) | 2 nodes; shallow snapshot + 2 updates | C1/C3 (state = oplog, text = sender's) | cex, 12 states, 29 min | no cex, 17 states, 40 min |
| yrs #774 → #761 | `3ef10d7` → `9a9e16f` (PR #739, released in v0.28.1) → `8a2e07e` (PR #769) | 3 nodes; edits of the issue's 4 updates | C1 ∧ C2 | cex, 10,692 states, 20 min | #739: cex, 10,513 states (incomplete fix); #769: no cex, 11,599 states, 23 min |
| yrs #779 | `4378454` (v0.28.2) → `1496e1d` (PR #780) | 3 nodes; edits of the fix's test | C1 | cex, 14,402 states, 59 min | no cex, 15,032 states, 86 min |

Native cross-check: `modelchecking/crdt/rust/yrs-774/native/` runs the same harness edits natively
over every order. Its state count for #774 (11,599) equals the Maude count, and its bad terminal
states match the Maude counterexamples (#774: 220 / 12 / 0 of 1,200 for bug / #739 / #769;
#779: 8 / 0 of 1,464; the #779 fix count, 15,032, also equals the Maude count).

Next CRDT cases (bug/fix confirmed on GitHub, not run): yrs #677 → PR #711, automerge #702 →
PR #703, loro #1185 → PR #1209. Scaled verification (no known bug): 4 replicas of the fixed
#774 and #779 scenarios, the target of the POR evaluation.

### TEE

Setup: the TA source is compiled unmodified with real wasi-libc; GlobalPlatform calls are host
imports in Maude (`raft/raft-host.maude`, GP section); `tee/tee-os.maude` models the OP-TEE
single-instance, multi-session TA (the first open creates the instance, the last close destroys
it) and orders each client's requests. Abstractions, stated with every result: MAC is xor with
the key, storage is read-only with fixed contents, random bytes and time are constants.

**KMGK Gatekeeper** (`modelchecking/tee/kmgk/RESULTS.md`). Scenario of the lab's
`kmgk/scenarios/sessions.maude`: attacker `open enroll:7 verify:8*5 close open verify:8`, holder
`open`; all interleavings of the two clients.

| Property | Meaning | Bug (`b5a86e5`) | Fix (`fix.patch`, ours) |
|---|---|---|---|
| K1 throttling | the sixth wrong guess in one session gets `ERROR_RETRY` | holds | holds |
| K2 holder keeps throttling | if the instance was never destroyed, the attacker's last guess gets `ERROR_RETRY` (`finished ∧ destroys == 0 ∧ O1 ≠ 3` unreachable) | **violated**, 7 cex, 65 states | holds, 65 states |
| K3 reachability checks | alone: last guess not throttled; with a holder: RETRY / failure reachable | as in RESULTS.md | as in RESULTS.md |

The fix moves `InitFailureRecords()` from `TA_OpenSessionEntryPoint` to `TA_CreateEntryPoint`; it
is not upstream. The lab's hand model (unpublished case study in tee-formal-analysis `kmgk/`) omits
the session entry points and reports K2 as holding; the real code violates it.

**MQT-TZ** (not run at paper scale). The TA already translates and runs (single session, OOM
enumeration: `raft/logs/tee-oom-*.log`). To do: the paper scenario (2 publishers, 2 subscribers, 1
broker, 2 topics), the threats NON / OOM / MSG (message intruder), and the lab's properties, on
the original TA and RA and on the lab's `fix.patch`:

| Property | Meaning (lab `properties.maude`) | Kind |
|---|---|---|
| P1 | without memory errors, a sent message is eventually received by its subscriber | liveness (LTL) |
| P2 | after a TA panic, subscribers receive no more messages | safety |
| P3 | after a memory error in the TA, subscribers receive no more messages | safety |
| P4 | once the TA runs, it eventually terminates | liveness (LTL) |
| P5 | each publisher's messages reach a subscriber in order | safety |
| P6 | the TA never handles more than five tasks | safety |

Expected from the papers: P2 (MSG) and P3 (OOM) violated on the original, all hold after the
patch. The environment (clients, broker, threats, propositions) is written in Maude, as in the
lab's model (about 1,000 lines there); only the TA and the RA's TEE calls run as Wasm.

### Raft after POR

Raft is not part of the main set: the bugs lie about 20 steps deep, and a full search from the
initial state is out of reach (willemt WRaft#1: 2 h INCOMPLETE for both versions; with memo, depth
10 = 32,994 states in 12 min, about 5x more states per 2 steps). Plan:

1. Implement POR (independence of events at different nodes) and re-measure depth growth.
2. If WRaft#1 then completes from the initial state within 2 h, add it as a full-search case.
3. Otherwise report Raft as a replay case: the first part of the counterexample is replayed and the
   rest is searched freely, as SandTable confirms its bugs. Bug versions already give
   counterexamples this way (daos PreVote: assertion trap, 14,766 states; OmniPaxos #172: 113
   states after a 9-step prefix); the fixed versions must pass the same search (daos fix: 1 h
   INCOMPLETE so far).

Properties: the SandTable invariants of each bug (Election Safety, Log Matching, the daos
assertion, OmniPaxos's decided-log agreement).

### Reductions to evaluate

| Reduction | What it removes | Status |
|---|---|---|
| Invisible transitions | Wasm steps inside one handler; a handler runs as one transition (`atomic`) | used in all results; proof (stuttering equivalence, confluent handlers) to do |
| Memo | recomputation of the same handler on the same node state | measured: same results, 11.5x faster on Raft |
| POR | orders of independent events (different nodes) | not in Maude; native state graphs: 3.1-3.2x (3 nodes), 8.0-8.4x (4 nodes) |

Dropped: smart contracts (ckBTC handler 23 min; NEAR: single transaction), redisraft, etcd raft,
Malachite, foca #25 (deterministic livelock), ICDex, CCF, chitchat, KeyMint (no bug/fix pair).

## Positioning

- A model checker for Wasm already exists: Waver (Raad, Kokologiannakis,
  Vafeiadis, Watt, OOPSLA 2026). It is a stateless model checker for Wasm 3.0
  shared-memory concurrency, built on wasm2c, LLVM and GenMC, and evaluated on
  litmus-style programs. Never claim "the first Wasm model checker".
- What is specific here:
  - The Wasm semantics are derived from the official SpecTec specification.
  - The program under check is the real compiled binary.
  - The interleavings explored are of message passing and host calls between
    instances.
  - LTL is available.
- Automatic model generation from code also exists: Specula (arXiv 2607.25333)
  produces TLA+ with an LLM. The contrast is that such a model approximates the
  code, while here the binary itself runs under the specification semantics.

## Result status

Results so far, which live under `modelchecking/*/logs`, were produced:

- with translator snapshot `1176f10` (`opt/kstate-embedding`), and
- for the earlier C Raft runs, with the hand-written `libc.c` (KMGK links wasi-libc).

Some runs also restricted the order with `--seq` or `--replay`.

They are therefore preliminary. A reportable result needs all of the following:

1. The translator revision chosen for the paper, recorded with any dirty changes.
2. A wasi-libc build for C programs, with the remaining imports listed.
3. A harness that does not script the bug path, with any restriction stated.
4. Buggy and fixed runs under identical bounds and commands.
5. Full result accounting. A timeout or an incomplete search is not a PASS.

Open decisions:
- which translator revision to use;
- how `rand` is modeled once wasi-libc is linked;
- the abstraction for ckBTC;
- the fairness assumptions for each liveness property.
