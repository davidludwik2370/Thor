# Native parser startup and compile-time helper costs

Measured on an Apple M1 Pro running macOS 15.6 with Odin `dev-2026-10:8169255b9`. The baseline is `d7d2f1e`, the compiler from the previous performance round. The candidate is `6232684`. [Previous measurements](transpiler-2026-12-02.md) · [Raw timings, profiles and validation](parser-helpers-2026-12-02.json)

## End-to-end sandbox build

In seven paired rounds, a full sandbox build including Odin and linking went from **1,220 to 1,054 ms cold** (13.6% less time) and **508 to 426 ms warm** (16.2% less time). Every executable produced the same stdout. Each round used a fresh cache followed by a warm build. Both builds regenerated the output directory and executable.

The previous report measured the installed `thor build` at 1,214 ms cold and 512 ms warm. Repeating that procedure with the updated `~/Thor` launcher measured **1,048 ms cold and 428 ms warm**. Direct Odin took 225 ms on the emitted source and 205 ms on the handwritten equivalent. Thor and both Odin executables produced identical output.

## Transpiler timings

Median elapsed milliseconds for release compilers in fresh processes. Both used the same Thor sources, native frontend executable, SDK and machine. Timed runs alternated compiler order across five pairs per workload, with three for the large language demo. A cold run started with empty project and shared compiler caches. A warm run reused those caches and wrote to a fresh output directory. The native frontend executable and OS file cache were already warm. This table excludes final Odin compilation and linking.

| Workload | Cold before | Cold after | Warm before | Warm after |
|---|---:|---:|---:|---:|
| Sandbox | 953 | 807 | 266 | 190 |
| Hilo | 409 | 360 | 156 | 148 |
| Othello | 306 | 270 | 97 | 90 |
| Poker | 2,544 | 2,265 | 450 | 374 |
| Parallel example | 1,693 | 1,378 | 386 | 299 |
| 280 callback functions | 245 | 228 | 115 | 103 |
| Language demo | 13,950 | 13,500 | 880 | 793 |
| 16 explicit scalar `#run` constants | 6,776 | 692 | 187 | 102 |

All generated Odin files matched byte for byte between compilers and across cold and warm runs. Differences of a few milliseconds can be ordinary timing variation.

## What changed

- **Parser startup.** The cold parallel example previously launched 254 parser processes. The candidate handled those files with 4 workers. Warm builds started zero. Each worker discards its per-file arena and resets diagnostics and temporary storage between requests. In a separate macOS measurement, one worker parsing a 750-declaration file peaked at roughly 5.5 MiB RSS for one file and 5.4 MiB after 128 requests.
- **Native evaluation.** Adjacent file-scope constants that explicitly evaluate eligible pure scalar calls with literal arguments can share a helper compilation. Each request retains its own dependency and result keys. An empty cache qualifies. Explicit calls run separately with `--no-cache` or a finite per-request timeout. Failed batches fall back to the ordinary path for individual source diagnostics. The 16-constant fixture went from 16 helper compilations to one. The language demo still required 25, including aggregate results, local requests and generics. The stage profiles break out time spent compiling and executing these helpers.
- **Helper overhead on warm builds.** Toolchain validation reuses the Odin version and root already queried during frontend bootstrap. SDK files are still read and hashed, with independent reads distributed across the bounded compiler worker count. Helper completion now wakes the waiting thread, and Unix process-group cleanup uses an OS call.

## Validation

The native Windows 11 x64 release build passed seven bucket-lock regressions and nine integration tests. These cover process death during a write, interrupted compiler builds, concurrent writers, partial-record recovery, subsequent warm hits, parser reuse and explicit evaluation. The macOS gate ran 363 selected compiler integration tests with one platform skip, plus the Rust library and assertion-hygiene suites. The native parser protocol was exercised in checked, assertions-disabled and unchecked release builds. The sole macOS skip exercises Windows UNC command syntax and passed on the Windows 11 PC.

Stress testing exposed a shutdown race when a sibling process held a parser pipe open. A process sample showed the compiler had finished transpiling and was joining a stderr reader. The final compiler serializes parser launches, reaps its child directly, and finishes normal shutdown independently of pipe EOF. A regression deliberately holds stderr open in a second process. All 50 additional cold and 50 warm poker builds completed with the fix. Parallel test runs also exposed a Unix cache lock that could outlast its writer while another process held a duplicate file descriptor. The writer now explicitly unlocks after publication. A two-owner regression verifies that the next lock stays held when the duplicate closes. Four of 60 parallel library-suite runs failed before explicit unlock. All 100 consecutive runs of the 145-test library suite passed afterward.

Odin `dev-2026-10:8169255b9` intermittently crashed in `lb_type_internal` during these runs, once compiling a Thor helper and once compiling the handwritten Odin equivalent directly. The direct-Odin timing series was repeated in full. The affected compile-time-mode test passed five standalone reruns, the full 35-test mode suite and the final compiler gate.
