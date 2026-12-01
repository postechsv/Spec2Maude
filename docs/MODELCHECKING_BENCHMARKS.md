# Model-checking benchmarks

This file describes the benchmark set chosen to evaluate model checking of real
Wasm programs with Spec2Maude (decided 2026-12-02). Each program is compiled to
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
program source (C, Rust, Go, Motoko)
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

| Role | Benchmark | Language | Upstream | Bug → fix | Property | Hand model to compare |
|---|---|---|---|---|---|---|
| Main | ckBTC minter race | Rust (ICP) | dfinity/ic | `fc44b5a5` → `24147deb` | safety (`Inv_No_Unbacked_Ck_BTC`) | TLA+/PlusCal (arXiv 2506.05932) |
| Raft | willemt/raft WRaft#1, WRaft#4 | C | willemt/raft | `e428eeb` → `tangruize/willemt-raft` `9d03b48` (fix commit `0159f41`, PR #118 not merged) | safety (+ liveness on the fixed version) | TLA+ (SandTable, EuroSys'24) |
| Raft | daos PreVote | C | daos-stack/raft | PR #70 `eb35fdc` | safety (assertion) | TLA+ (SandTable) |
| Raft | redisraft stale read | C | RedisLabs/raft | `b840945` → `5d7915f` (`RAFT_LOGTYPE_NO_OP`) | safety (linearizable read) | TLA+ (SandTable) |
| Raft | etcd raft #148, etcd#12133 | Go (`wasip1`) | etcd-io/raft, etcd-io/etcd | #148 → PR #149 `073f90d1`; #12133 → PR #12134 `d0e4fe56` | safety | TLA+ trace validation (etcd-io/raft PR #113) |
| Consensus | OmniPaxos #172 | Rust | haraldng/omnipaxos | PR #173 | safety | none |
| TEE | MQT-TZ | C (TA + RA) | tee-formal-analysis (FASE'24) | — (properties P1–P3) | LTL (P1 liveness) | Maude (FASE'24) |
| CRDT | yrs #670 | Rust | y-crdt/y-crdt | PR #739 | safety (convergence) | none |
| CRDT | automerge #595 | Rust | automerge/automerge | PR #599 | safety (convergence) | none |
| CRDT | loro #1215 | Rust | loro-dev/loro | PR #1281 | safety (convergence) | none |
| Liveness | foca #25 (SWIM) | Rust | caio/foca | `8f8b0bd5` | liveness | none |
| Liveness | Malachite #850 (Tendermint) | Rust | informalsystems/malachite | PR #862 `f3f1268c`, PR #859 `088151f8` | liveness (+ #895 safety, PR #921 `3c125548`) | none |
| Smart contract | ICDex SS-ICDEX-000 | Motoko (ICP) | iclighthouse/ICDex | `1599c143` | safety (double withdrawal) | none |

Optional if time allows: CCF aft (#5325 → PR #5326 `31ef76a0`), chitchat (#121
→ PR #122 `ec1dbbee`), NNS governance (PR #3226 `d19a1b45`).

Dropped:
- canonical/raft and tikv/raft-rs: no usable fix pair.
- ckETH, cw20-ics20, Polytone: a new host is needed, and they are lower priority.
- NEAR intents: appendix only, single transaction.
- quinn, smoltcp, lwIP, str0m, TigerBeetle, LDK, OpenThread, matrix-sdk,
  icRouter: too large, no fix commit, or no Wasm build.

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
- for the C benchmarks, with the hand-written `libc.c`.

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
