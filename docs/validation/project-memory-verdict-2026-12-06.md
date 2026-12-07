# Project memory verdict validation, 2026-12-06

The opt-in verifier ran on Apple Silicon macOS against the 22 local Thor entry packages and every configured vet entry in the 22-repository Odin integration manifest. The build/test comparison used the pinned Odin baselines and the idiomatic Thor snapshots. A compile error prevents a verdict. Missing native prerequisites and missing baselines are recorded separately.

| Suite | Entries | Results |
| --- | ---: | --- |
| Local Thor projects | 22 | 21 undetermined, 1 compile error |
| Upstream vet recipes | 160 | 145 undetermined, 15 compile errors |
| Upstream build, check and test recipes | 175 | 156 matched Odin, 9 differed, 7 lacked a usable Odin baseline, 3 needed an unavailable native runtime |

No real entry received a safe or unsafe verdict in this run. Common barriers include imported package initialization, global state, opaque callbacks and the native test harness. The [per-project results](project-memory-verdict-2026-12-06.json) include each recipe group, compile failures and local leak counts. The [integration runner](../../tests/integration/README.md) can reproduce the per-location reports.

## Poker

On `poker_pmap`, vet reported 28 undetermined locations or reasons. One is the import of `core:thread` at `poker.thor:8`. The simulation actually starts workers at line 465 and joins them at line 469. A single-threaded execution cannot establish the lifetime of shared worker storage. Other gaps include SDK package initialization and runtime calls. The separate leak analysis found zero definite leaks and five unverified findings.

On warm runs, ordinary lifetime/leak vet took about 0.43 s and project mode took about 0.43 s. The new proof stage itself took 0.27–0.38 ms on poker. Across the 145 upstream verdicts the median time in that stage was 0.10 ms and the maximum was 23.65 ms. These projects generally reached an unsupported operation early. These timings measure this corpus and exclude parsing, existing vet checks and native compilation from the proof-stage figure.

## Unsafe witness

This regression case passes a view into a helper after releasing the backing allocation. Vet checks it statically. The last frame points to the read inside the helper.

```thor
package main
consume :: proc(xs: []int) { _ = xs[0] }
main :: proc() {
    values := make([]int, 3)
    view := values[1:]
    delete(values)
    consume(view)
}
```

| Source location | Trace |
| --- | --- |
| main.thor:3:9 | Enter main on the initial thread. |
| main.thor:4:15 | Allocate 3 integers (allocation 1). |
| main.thor:4:5 | Bind 'values' to allocation 1. |
| main.thor:5:5 | Bind 'view' to allocation 1. |
| main.thor:6:5 | Release allocation 1. |
| main.thor:7:5 | Call 'consume'. |
| main.thor:2:34 | Use of allocation 1 after its release. |

The Rust library suite passed all 147 tests. The selected compiler, lifetime and assertion regression run passed all 138 tests. A final CLI, verdict and integration-runner smoke test passed all 71 tests, with overlap between these runs.

Vet exited 3 with zero leak findings. The regression suite also checks the safe cleanup order, untaken branches, allocator failure, checked traps, and outcomes that depend on an unknown callback or checked function result. An independent 32-case matrix varies branch selection, alias targets, which allocation is released, and the order of release and read.

## Build and test differences

| Project | Mismatched recipes | Observed blocker |
| --- | ---: | --- |
| Up05/toml_parser | 1 | Pure callback verification exceeded its specialization budget. |
| ariaghora/anvil | 2 | Native syntax error at the block statement originating at tensor.thor line 916. |
| BuLEEto/Skald | 1 | The ordinary test recipe timed out at 900 s. Separately, vet reported unverified generic specializations. |
| kvist-lang/kvist | 4 | Ordinary procedure values could not satisfy a pure callback contract in the migrated code. |
| Samudevv/runic | 1 | Checked fn ownership analysis could not establish the returned storage at an or_return exit. |

The unchanged compiler at `0711cd9` reproduced the vet diagnostics in all five projects and in the local `ascending_primes` package at line 20. The timeout is the observed outcome of this run. Six upstream Odin examples and Anvil's third entry had no usable Odin baseline and were still attempted in the vet sweep. Three runtime comparisons were unavailable for oasync and karl2d. A baseline match means Thor matched the recorded native outcome, including a failing native test where applicable.
