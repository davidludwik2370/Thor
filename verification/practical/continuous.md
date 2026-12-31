# Fixed and rotating compiler comparisons

[Stage 8](../phase3/hardening-roadmap.md) · [Schedule](rotation.py) · [Runner](continuous.py) · [Regression tests](../../tests/test_continuous_generation.py)

Every run repeats the same reviewed inputs and tries new combinations of
callbacks, generic results, ownership transfers, cleanup and staged evaluation.
The local release tier selects a cycle by UTC calendar day. The [practical
workflow](../../.github/workflows/practical.yml) uses its run number, so rerunning
a job reproduces its inputs. Pull requests use the fast sample. Main, version
tags and manual runs use the larger sample. Ordinary builds do no extra work.

## Reproduce a run

Use the reviewed Odin SDK and a fresh directory. Substitute the cycle from
the report to reproduce an earlier sample.

```sh
set -e
python3 tools/build_compiler.py
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/continuous.XXXXXXXX")
python3 -m verification.practical.continuous run "$D/fast" --cycle 0
python3 -m verification.practical.continuous run "$D/large" --size release --cycle 739980
python3 -m verification.practical.continuous check "$D/large"
python3 -m verification.practical.continuous combine "$D/fast" "$D/large" > "$D/combined.json"
```

Each directory records the plan, observations as they arrive, and JSON and
Markdown summaries. `check` rebuilds the inputs and predictions offline and
checks the run configuration, binary digest, evidence and counts. `combine`
requires complete passing reports for the same compiler and platform. Identical
probes count once and their observations must agree. These checks validate
report consistency. They cannot attest that a particular executable ran.

## What rotates

* The 18 pinned probes use composite seeds 0, 63, 77, 114 and 159, a released
  result diagnostic, and four memory scenarios from seed 73129. A digest
  protects the source and predictions. Review any change before updating
  `FIXED_PLAN`. The [retained cases](regressions/continuous/) run in addition.
* Fast selects five layouts covering all result shapes, one rejection and
  12 memory scenarios. Every 32 consecutive cycles visit all 160 layouts.
  Release selects all layouts, all 12 rejection categories and 96 memory
  scenarios. Five consecutive release cycles cover the 800 layout and profile
  pairs. Profiles include checked, debug, optimized, assertions disabled and
  unchecked optimized builds. Skipped cycles contribute no coverage.
* A runtime probe can batch several programs. Four paths per program run
  cold and warm. The [execution oracle](execution.md) predicts runtime and
  staged values, transfer scores and ordered effects. Rejection probes use
  `check` and compare diagnostic codes, text and locations.
* Each [memory scenario](memory-differential.md) checks both procedure paths
  with vet and a checked function through transpile and vet. These inputs
  never run natively. A wrong verdict, unrelated refusal, missing witness or
  unexplained unknown fails the run. A rotating procedure may remain
  undetermined with a reason. Fixed and retained cases must stay decisive.

## Reproduce and keep a failure

Each mismatch saves its original source and recipe before any reduction.
For the first three, the runner checks reproduction, tries up to 40 shorter
candidates each and checks the final result again. It can isolate a program,
remove statements, simplify expressions or remove memory operations. Each
candidate must pass the independent model and preserve the discrepancy.
The report distinguishes a fixed point under these edits, a budget stop and
an unstable result. Interruptions and timeouts cannot yield a passing report.

```sh
F="$D/large/failure-1/reduced.json"
python3 -m verification.practical.continuous replay "$F"
# After repairing the compiler and rebuilding it
python3 -m verification.practical.continuous replay "$F" --expect-fixed
# After reviewing the reduced case, choose a unique label
python3 -m verification.practical.continuous retain "$F" result-cleanup
```

Replay regenerates the case from its recipe, checks the accompanying source
and oracle, and requires the expected outcome twice. Use `original.json` if no reduction was saved. Retention
requires a stable reduced case and two decisive correct observations. Review
the new source and manifest together. CI never edits the retained corpus.

## Local baseline on macOS ARM64

| Sample | Cycle | Probes | Wall time |
| --- | ---: | ---: | ---: |
| Fast | 0 | 70 | 9.6 s |
| Release panel | 739980 | 426 | 86.6 s |
| Fast | 26843543 | 70 | 13.5 s |

The three samples shared 20 checks and produced 526 distinct probes, with
1,400 runtime path observations, 15 expected diagnostic rejections and
498 static decisions. There were no mismatches or unresolved verdicts.
Two deliberately changed observations tested reduction and replay separately.
They receive no compiler coverage credit.

The combined sample exercised 15 of 94 rule keys, 172 of 800 layout and
profile pairs and 15 of 1,472 applicable rejection pairs. The other 79 keys,
628 profile pairs and 1,457 rejection pairs lack dedicated evidence in this
sample. The generator also checks two exclusions only in its model
(`effect in fn` and `empty view`). These are counts for this panel alone.
The proof inventory independently records 437 proved and 189 open model
obligations, with 28 open production obligations.
