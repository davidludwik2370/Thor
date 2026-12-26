# Step 3 — generated Thor programs

[Roadmap](../phase3/practical-roadmap.md) · [Coverage baseline](baseline.md) · [Generator](programs.py) · [Runner](campaign.py) · [Regression tests](../../tests/test_generated_programs.py)

## Results on macOS ARM64

On 2026-12-26 the [recorded run](generation.json) matched every expected
observation and located every intended error after the diagnostic fix.
No case was skipped on this host. macOS x64, Linux ARM64 and x64, and
Windows ARM64 and x64 were unmeasured.

| Profile | Matched valid routes | Correctly rejected invalid builds | Failures |
|---|---:|---:|---:|
| Checked | 1,536/1,536 | 120/120 | 0 |
| Debug | 1,536/1,536 | 120/120 | 0 |
| Assertions disabled | 1,536/1,536 | 120/120 | 0 |
| Optimized | 1,536/1,536 | 120/120 | 0 |
| Unchecked | 1,536/1,536 | 120/120 | 0 |
| **All** | **7,680/7,680** | **600/600** | **0** |

Each profile includes eight policy and cache combinations. Every rejection
family contributed three cases per combination, or 120 across profiles.
Check the saved denominators, source fingerprints and observations with
`python3 -m verification.practical.campaign --check verification/practical/generation.json`.

## Reproduce a seed

From the repository root, choose an unsigned 32-bit integer. The generator
uses a versioned sequence of choices local to that seed. It takes no compiler
feedback. Generating other programs first or grouping them differently
leaves the function bodies and their two expected observations unchanged.

```sh
python3 -m verification.practical.campaign --seed 11
python3 -m verification.practical.campaign --seed 0 --fault out-of-scope
python3 -m unittest tests.test_generated_programs
```

To repeat the measurement locally, use a fresh output path. The runner
requires the native compiler, the repository SDK and Odin. It records each
completed pair in a JSON lines file and writes the final packet alongside it.
The check command recomputes the plan, expected observations and negative
locations from source. It performs no builds. Include `--details` to see
counts by configuration, form and rejection reason.

```sh
set -e
python3 tools/build_compiler.py
mkdir -p dist/validation
D=$(mktemp -d "$PWD/dist/validation/step3.XXXXXXXX")
python3 -m verification.practical.campaign --run "$D/measure.jsonl" --jobs 2
python3 -m verification.practical.campaign --check "$D/measure.json" --details
```

## What a positive case means

Each seed produces a pair of functions. A checked `fn` creates two length-three
slices. It reads the first through an alias to compute the second. Each branch
transfers one whole owner and releases the other, immediately or on exit. The
caller borrows the result, enters one to three nested blocks, then takes
either an early return or the fall-through path. It cleans up explicitly,
with `defer` or through a scoped binding. The only statement guards are the
input Boolean and its negation. Both inputs run.

Expression generation composes calls through function values, generic
readers, comparisons, short-circuit operators, ternaries, switch expressions,
`or_else`, arrays and negative indexing. The recursive budget starts at
1–4 and decreases for every child. At most two successive tail views of a
length-three slice leave at least one element. Helpers have no recursive
calls. The observer's only loop walks a bounded trace.

The Python evaluator checks types and visible names even in skipped expression
arms. It records effects only on the selected path. A view carries its owner's
identity. Exiting a block restores lexical bindings and unwinds its cleanups in
reverse order. A return captures its operand before that unwind. The selected
owner must still be live afterward, and the caller must leave no owner live.
The evaluator rejects invalid trees before invoking Thor.

Each output line has the form `folded runtime|site,site,...`. The first value
comes from a `#run` call that reads both ends of the transferred slice. The
second value and numbered trace come from the runtime caller. The trace
covers argument order, skipped operands, block exits and cleanup markers.
A tracking allocator checks for outstanding allocations and bad frees after
the caller returns. Explicit conditional panics keep these checks active
when assertions are disabled. The allocator observes the runtime call only.

## Fixed sample

Version 1 uses seeds 0–95. This table counts distinct seeds by the producer's
first read and the caller's cleanup. Every cell is exercised for both inputs
in each measured configuration.

| Read | Explicit | Deferred | Scoped | All |
|---|---:|---:|---:|---:|
| Direct index | 9 | 17 | 7 | 33 |
| Generic helper | 11 | 10 | 4 | 25 |
| Callback | 18 | 12 | 8 | 38 |
| Total | 38 | 39 | 19 | 96 |

The two producer exits use immediate release in 28 seeds, deferred release in
26 and a different choice on each exit in 42. The sample contains 30 callers
with one nested block, 28 with two and 38 with three. Feature counts in
`--details` refer to the presence of syntax anywhere in a seed, including
skipped arms. They overlap. For example, a deferred release in the producer
also counts as `defer` when the caller releases its result explicitly.

### Negative controls

Each of seeds 0, 1 and 11 gets each of five separate changes. The generator
checks the predicted reason before building. Each invalid source stands
alone with an empty entry point and no `#run`. The runner never executes a
negative case, even if accepted. It requires exit 1, no executable and a
single primary error on the original file and predicted line, with the
expected diagnostic code and message fragment.

| Change | Required location |
|---|---|
| Omit one branch's cleanup | Named allocation that can remain outstanding |
| Read an alias after releasing its owner | Read through the alias |
| Defer deletion of the returned owner | Invalid return |
| Pass a Boolean to the integer constructor | Mismatched argument's statement |
| Move a declaration into a narrower scope | Use outside that scope |

### Saved failure

[Seed and original diagnostics](regressions/scope-diagnostic.json) · [Hand-reduced source](regressions/scope-diagnostic.thor)

Seed 0 with `--fault out-of-scope` produced three inconclusive lifetime
diagnostics with `-o:speed` or `-build-mode:exe`. The checked build identified
the undeclared name at line 51, column 17. Removing the helpers, caller,
branches and allocations left a six-line file. The optimized build still
gave two inconclusive errors. The correct location was line 4, column 12.

Thor's auxiliary `odin check` received build-only flags. Odin rejected those
options before reporting the source problem. Thor now filters the flags for
that check using the command catalogue and preserves applicable flags such as
`-define`. The regression checks the original and reduced spans, conditional
selection, test mode and preservation of an independent cleanup error.

## Measurement protocol

Valid batches contain 16 seeds and one compile-time request. A pair builds
the same source twice with a dedicated temporary cache, first empty, then
reused. The executable is removed between builds. Reuse describes the cache
history and does not assert that every lookup hit. A build or execution
failure fails all observations in its batch. A mismatched line identifies
the specific seed and input. Missing pairs cannot count as a complete run.

Five profiles (checked, debug, assertion-disabled, optimized and unchecked)
cross four compile-time policies (normal, required, aggressive and override)
and two cache histories. Each of the 40 configurations has 192 valid route
observations and 15 compile-only cases. This gives 420 pairs or 840 build
commands. The route counts include repeated observations under different
options. The samples cover a bounded grammar. They provide no universal
claim about programs, feature combinations, memory safety or diagnostic
quality outside it.
