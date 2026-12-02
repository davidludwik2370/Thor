# Transpiler performance and cache recovery

Measured on an Apple M1 Pro running macOS 15.6 arm64, with release builds of the Rust compiler and Odin `dev-2026-10:8169255b9`. The baseline is `df824f7` with a healthy cache. The candidate is `20d62c3`. [Raw measurements and stage profiles](transpiler-2026-12-02.json)

## Production timings

Elapsed milliseconds, median of five paired rounds per project and three for the large demo. Each invocation ran in a new process, with both compilers using the same source tree, runtime and Odin. The order alternated by round. The cold run started with an empty `THOR_CACHE_DIR`, which covers project and SDK records. The warm run reused those records. Both wrote a new output directory. The installed frontend executable and the OS file cache were warm. These are `thor transpile` timings, including compile-time helpers and excluding final executable compilation.

| Project | Cold before | Cold after | Reduction | Warm before | Warm after | Reduction |
|---|---:|---:|---:|---:|---:|---:|
| sandbox | 1,017 | 981 | 3.6% | 289 | 281 | 2.8% |
| hilo | 444 | 423 | 4.7% | 170 | 162 | 4.9% |
| othello | 321 | 316 | 1.6% | 106 | 104 | 2.4% |
| poker | 2,717 | 2,533 | 6.8% | 500 | 468 | 6.3% |
| parallel | 1,766 | 1,725 | 2.3% | 407 | 399 | 2.1% |
| callbacks | 261 | 251 | 3.7% | 124 | 118 | 4.9% |
| demo | 14,593 | 13,917 | 4.6% | 927 | 889 | 4.1% |

The callback workload contains 280 different higher-order functions over `int`. The other rows use actual applications or repository examples. The measured values describe these workloads on this machine. Differences of a few milliseconds can fall within ordinary run-to-run variation.

**End-to-end sandbox build.** After updating `~/Thor`, the regular `thor build` took **512 ms** with a warm cache and **1,214 ms** with an empty shared and project cache. Direct Odin took **225 ms** on the generated code and **205 ms** on the handwritten equivalent. The three executables produced identical stdout. The warm timings use 12 rotated rounds in the unchanged sandbox. The empty-cache measurement uses five builds with separate temporary outputs. The previous healthy Thor measurement was 513 ms, and the previous run with abandoned directory locks took about 1.19 s.

## Where the time goes

A separate instrumented pass on the revised compiler attributed the following elapsed time. Profiles include instrumentation. A stage can include child-process waits, and concurrent workers overlap, so stage totals are not CPU percentages.

| Workload | Observed work |
|---|---|
| Warm sandbox | About 119 ms in compile-time scheduling, 30 ms in frontend bootstrap and 30 ms in file emission. A process sample traced much of the scheduling time to reading and hashing the toolchain and SDK to validate compile-time results. All 43 source files hit the syntax cache. The fn safety pass took 0.26 ms. |
| Cold poker | Three native helper compilations. About 0.70 s in their Odin backend, 0.67 s elsewhere in the native-helper stage, 0.51 s in type and dependency discovery, 0.14 s in callback checking and 0.11 s in call planning. |
| Cold parallel | Parsed 254 files and about 148,000 nodes. Discovery took 0.54 s and syntax teardown took 0.08 s. |
| Cold language demo | Twenty-five helper compilations. About 5.69 s in their backend and 5.01 s elsewhere in the native-helper stage. The compiler made 4.3 million name lookups. Callback checking took 0.95 s, type discovery 0.64 s and call planning 0.51 s. |
| Cold Hilo and Othello | Neither required a native compile-time helper. Hilo spent about 0.17 s in project loading. Othello spent 0.21 s in type and dependency discovery. |

The production sample of the cold demo put repeated syntax-kind comparisons at the top of the Rust CPU samples. Older code dispatched across the known kind spellings to compare a tag with a string. The revised compiler compares the existing spelling directly, and the callback walker matches enum tags. Ordinary callback visits use one bit per AST node. The walker borrows the node's children directly. Generic visits still distinguish their type substitutions.

The lexical index records which nodes have a conditional ancestor. Most definitions can establish that they are unconditional with one bit lookup. Definitions below `when` or `#switch` still evaluate their actual conditions. Contextual array arguments are indexed by marking the ancestors of each bracket literal, which bounds repeated walks through nested calls. Compile-time resource discovery keeps a list of the few relevant calls per immutable source. Each request still resolves the paths in its current project and validates their filesystem dependencies.

A separate counting-allocator run measured the Rust process through project lowering. It excludes memory allocated by Odin, the parser executable and other children. Poker went from 6,205,845 to 6,114,969 heap allocations, with 33.1 MiB fewer cumulative requested bytes. Peak live storage was about 213 MiB in both builds. The sandbox peak fell from 94.9 to 92.5 MiB. These are changes to work performed within a fresh process. The counting allocator was disabled for production timing.

Comparing emitted files uncovered a pre-existing reproducibility issue. Compiling the same demo twice with the old binary could swap the order of the two proved type alternatives in an Odin compile-time guard. The candidate emits the concrete alternatives in stable order. All tested Odin files matched the baseline after accounting for that one ordering difference. All six candidate demo emissions matched byte for byte.

## Remaining opportunities

The [parser and native helper follow-up](parser-helpers-2026-12-02.md) measures the first two items below and includes the native Windows 11 locking results.
The third item is measured in the [AST and type-query follow-up](ast-types-2026-12-02.md).

- **Frontend startup and decoding.** A fresh parallel example launched 254 parser processes to read about 148,000 nodes. Batching small files through a parser worker could reduce process, pipe and JSON overhead. A prototype should compare diagnostics, ordering, timeouts and peak memory against today's per-file parser.
- **Compile-time helper preparation.** The demo builds 25 native helpers. For independent pure evaluations that require the same generated code, compiling one helper with several entry points could amortize Odin startup and compilation within a single fresh build. Source-dependent inputs, the execution order of effectful procedures and per-request failure reporting constrain which requests can share it.
- **AST and type-query memory traffic.** A Rust AST node occupies 216 bytes on this target. The poker allocation probe still records over six million allocations through lowering. Separating the frequently read tag, parent and span from rare metadata, or avoiding short-lived collections in call planning, merits its own allocation and CPU experiment. These measurements do not include hardware cache-miss counters.

## Interrupted and concurrent builds

Bucket ownership is tied to an open OS handle. On Unix the compiler locks the bucket directory. On Windows it opens a stable marker with exclusive sharing. The next writer can reuse a bucket immediately after process death and discard its unfinished temporary record. Live contenders can continue compiling. Existing published records in the previous store remain readable and participate in eviction.

Regressions kill a child while it holds the actual lock and has a partial record, interrupt a real cold build after publication starts, and run two compiler processes against the same cache. They check readable complete records, correct executable output and subsequent warm hits. A legacy marker fixture checks upgrade behavior and the combined quota.

On macOS, 143 Rust unit tests, 218 distinct targeted integration tests and seven assertion-hygiene tests passed. The library and tests also passed a Windows x64 MSVC cross-compilation check. Native Windows execution was unavailable during this run.
