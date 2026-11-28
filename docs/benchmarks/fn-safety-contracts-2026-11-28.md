# fn safety: managed storage, relocation, graphs and nullable entries

The third opt-in checker round adds contracts for language-managed numbers,
ordinary dynamic-array growth, nested opaque pure results, finite local heap
cycles and nil-dependent helper entries. The default remains
`--fn-safety=off`. Neither `prototype` nor `strict` is a memory-safety certificate.

## Method

The same optimized ARM64 compiler builds each workload with the analysis off and
in prototype mode. Each temperature uses seven paired measurements, alternating
which mode runs first. Cold runs have empty disposable compiler data caches;
the installed frontend and operating-system caches remain available. Warm runs
use independent, prewarmed caches for each mode. Builds use normal comptime
scheduling and one Odin worker. Profiling runs are separate from timed pairs.

The workload set contains `hilo_test`, `poker_pmap`, `examples/parallel`, a plain
no-fn control, 200 borrowed-slice functions, 40 owned-result/callback callers,
32 recursive readers, 32 heap/switch functions, and five new workloads with
24 callers each. The new workloads exercise managed-number copies/operators,
capacity-preserving and relocating growth, nested opaque callback results,
nullable pointer/callback entries, and cyclic local graphs carried through helper
summaries. Temporary caches, programs and generated outputs are automatically
removed. The source projects are not rewritten.

The 5% target applies to added build time. Negative measurements are timing
noise, not an optimization. Paired median percentages are distinct from ratios
of the independent median build times. Bootstrap intervals are exploratory
estimates from this small sample, not universal performance bounds.

## Results

All thirteen workloads meet the 5% median overhead target. The largest cold
median is **3.08%**, the largest warm median is **2.01%**, and the largest
exploratory interval upper endpoint is **3.86%**. These measurements are
from Darwin 24.6.0 on arm64; they are not a cross-platform bound.

| Workload | Cold off / on (s) | Cold overhead | Warm off / on (s) | Warm overhead | Safety phase (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `hilo_test` | 0.847 / 0.868 | +0.56% | 0.849 / 0.859 | +1.51% | 0.74 |
| `poker_pmap` | 4.012 / 4.025 | +0.45% | 1.431 / 1.444 | +0.79% | 3.34 |
| `examples/parallel` | 2.250 / 2.259 | +0.24% | 1.342 / 1.344 | -0.10% | 0.06 |
| Plain no-fn control | 0.184 / 0.184 | -1.20% | 0.178 / 0.181 | +1.39% | 0.00 |
| 200 borrowed-slice functions | 0.686 / 0.682 | -0.66% | 0.633 / 0.632 | -0.24% | 3.03 |
| 40 owned-result/callback callers | 0.554 / 0.560 | +1.57% | 0.538 / 0.544 | +1.27% | 2.79 |
| 32 recursive readers | 0.487 / 0.498 | +0.93% | 0.465 / 0.478 | +2.01% | 2.28 |
| 32 heap/switch functions | 0.513 / 0.527 | +3.08% | 0.501 / 0.494 | -1.83% | 5.44 |
| 24 managed-number functions | 0.630 / 0.625 | -0.81% | 0.612 / 0.614 | +0.22% | 1.01 |
| 24 growth/relocation functions | 0.490 / 0.487 | -0.12% | 0.470 / 0.468 | +0.68% | 4.04 |
| 24 nested-result callers | 0.501 / 0.513 | +0.98% | 0.492 / 0.492 | +0.73% | 2.56 |
| 24 nullable-entry callers | 0.483 / 0.488 | +1.40% | 0.463 / 0.474 | +1.99% | 3.58 |
| 24 local-cycle functions | 0.539 / 0.546 | +0.85% | 0.518 / 0.523 | +0.79% | 4.54 |

Every workload reports zero prototype gaps. The nullable-entry workload
includes 28 complete summaries, one explicitly specialized nil-entry summary
and 93 summary reuses. Nested-result callers produce 25 complete summaries;
growth, numeric and local-cycle workloads produce 24 each. A complete
prototype summary means no modeled obligation remained unresolved; it does
not certify every possible memory operation.

After the initial sweep, the nullable workload was strengthened to exercise
explicit nil/non-null pointer entry specialization as well as guarded
callbacks, then remeasured with the same unchanged compiler and protocol.
The original callback-only timings are retained under `superseded_workloads`
in the raw report. Both versions meet the target.

Compiler SHA-256: `1b8b4ab955c922a6bb2b3ee712b52596eafd9ae132aa1698c9f5445a41679e87`.

## Validation

The final release compiler passes all **106 focused compiler and live TLS test
methods**. The wider validation inventory contains **278 distinct regression
methods**, plus **136 Rust unit tests** and **seven assertion-hygiene checks**.
Runtime oracles cover checked builds, `-disable-assert`, and unchecked release
flags, using explicit comparisons and conditional panics. Tests cover aliases,
generic callbacks, all four comptime modes, warm `#run` revalidation, diagnostic
source ranges, unsaved TLS recovery, and emitted-source equality between safety
modes. Surrounding default-build suites were run before the final corrections
confined to the optional checker; the complete focused suite was then rerun
against the final compiler. One expanded callback-nil cleanup regression was
then rerun successfully against that same binary.

An initial combined test driver accidentally repeated `-thread-count` for
methods that already supplied it. Those rejected invocations are excluded from
the passing inventory and were rerun successfully with the corrected driver.
Single-worker runs avoid the native SDK's intermittent parallel-checker
failures observed during the earlier combined run.

The audit also corrected an ordinary-build ownership classification: a helper
calling `free` now shares its caller's scratch allocator. Borrowed `raw_data`
and explicit-allocator restrictions remain enforced, including through aliases
and generics. This correction is exercised with the optional checker disabled
as well as enabled.

## Mandatory-checking decision

The checker remains **opt-in**. The new supported cases have executable
acceptance and rejection tests, but remaining obligations include repeated
allocation generations, projected addresses, bulk reference-element copies,
spread/nonstandard growth, unresolved native effects and full validation of
the trusted lowering/runtime boundary. Nullable specialization and graph/type
traversal also have explicit budgets. Reaching a budget reports incomplete
analysis; it is never a proof of safety. Passing the timing target alone cannot
complete the [mandatory-checking gate](../fn-memory-safety-plan.md#gate-for-mandatory-checking).

[Raw timings, intervals, profiles and compiler hash](fn-safety-contracts-2026-11-28.json)
and the [validation inventory](fn-safety-contracts-2026-11-28.tests.json)
preserve the evidence. See the [prototype contract documentation](../fn-safety-prototype.md)
for the supported cases and remaining boundaries.
