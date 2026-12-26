# Thor compiler verification roadmap

[Current checkpoint](step-b-progress.md) · [Conditional statement and proof inventory](conditional-step-b.md) · [Long-term production target](P3FinalStatement.lean)

**Steps 1–9 complete for the practical roadmap on macOS ARM64.** The [coverage baseline](../practical/baseline.md) was refreshed after two
ownership checker fixes. [Seeded programs](../practical/generation.md),
[independent comparisons and rewrites](../practical/comparisons.md),
[bounded ownership cases](../practical/bounds.md), [isolated compiler
changes](../practical/mutations.md) and [reduction and replay](../practical/replay.md)
now have executable checks and a reconciled [release record](../practical/release.json).
Step 9 met the [fixed proof list and exit criteria](practical-proofs.md).
See the [composition, assumptions and counterexamples](../practical/selected.md),
[230 checked declarations](../practical/selected.json) and
[additional compiler comparisons](../practical/selected-runs.json).

The long-term goal is unchanged. Every valid Thor program within the published
conditions must translate successfully into Odin with its specified behavior.
Rejecting a valid program is a failure too. The immediate goal is to detect
mistakes in the compiler people actually run, while preserving useful proofs.

This plan supersedes the order of work in the [earlier plan](../../docs/validation/translation-phase3.md).
It keeps [strict B10](b10/README.md) open. Continue to measure formal claims,
checks of particular outputs and executed tests separately. A passing test
cannot fill a proof slot. A theorem about a model alone cannot certify a release.

## Sequence and exit criteria

| Step | Work | Evidence needed to finish |
| --- | --- | --- |
| 1 | Close conditional Step B and inventory the open proofs | Recheck the Lean implication against the independent user guarantee. Account for every external input, the shared observer and each open proof. Retain the strict gate and its negative controls. |
| 2 | Establish measurable coverage | Connect the [rule inventory](../../docs/semantics.json), [translation checks](../../docs/validation/translation-gate.md), existing generators and regressions to rule families, interactions and operating modes. Publish a baseline that distinguishes unsupported, skipped, tested and proved cases. Count projects separately. |
| 3 | Generate well-formed programs compositionally | Generate typed, scoped, terminating programs with explicit effects, lifetime constraints and reproducible seeds. Start with ownership, calls, order and early exits. Classify invalid cases separately. Save a failing seed and shrink it by hand as a first check. |
| 4 | Compare with independent results and Odin | Derive expected behavior directly from rules or independently written Odin, without reusing Thor lowering. Check ordinary build and run, unmodified standalone output, and vet against known cases. Compare ordered effects, results, diagnostics and exit status. Reproduce at least one known failure. |
| 5 | Test semantics-preserving rewrites | State and check side conditions for each rewrite. Compare original and transformed programs, including combined rewrites. Include negative controls for violated conditions, such as duplicating an effectful operand. |
| 6 | Expand bounded exhaustive checks | For each tractable family state its bounds, enumerate every admitted case and account for every outcome. Start with cleanup, aliases, conditional returns and callbacks. Report the first excluded form and keep limits explicit. |
| 7 | Measure detection of deliberately wrong translations | Run isolated compiler changes against the suite. Report detected, surviving, unbuildable, equivalent and inconclusive changes separately. Reserve unseen changes to test generalization. Turn survivors into targeted work. |
| 8 | Automate reduction, replay and continuous checks | Minimize while preserving validity and the observed mismatch. Replay failures as durable regressions. Split fast local checks from longer release runs, cap storage and retain seeds, options and results. Confirm a fresh run reproduces a saved failure. |
| 9 | Complete high-value proof work systematically | For each selected lemma record assumptions, precise scope, its link to a production obligation and an independent test. Recheck dependencies and identify unproved steps to shipping code. Report general proofs, bounded proofs and tests separately. |

Work in order, allowing small useful proofs alongside any step. For Step 9
prioritize ownership and memory safety, evaluation order, control flow and
cleanup, compile-time execution, generic calls and callbacks, type selection,
cache reuse, individual lowerings, then deployment details. Keep CLI regressions
in the executable checks throughout.

## How to count progress

* Track completed checkpoints and remaining active time for the current step
  in the [tracker](step-b-progress.md). Milestone fractions measure scope
  completed within a task. They convey neither confidence in correctness nor
  a fraction of total proof effort.
* For steps 2–8 report exercised, excluded and failed cases with a fixed
  denominator per family and configuration. Preserve failures across
  checked, assertion-disabled and unchecked builds where applicable. Compare
  against the semantics of each mode. Include cold and warm histories.
  Never classify an unknown vet result as a safety proof.
* For step 9 start with the [open work](conditional-step-b.md#proof-inventory).
  Record only what Lean checks without admissions. A useful sublemma may leave
  its parent obligation open. Reopen strict B when there is a defensible
  independent interpretation of the real host, Rust and Odin operations.
  Require the original production gate before claiming universal correctness.

## Reassessment after Step 9

The [joint result](../practical/proofs/Joint.lean) connects a staged value
after an edit to a borrowed argument in a specialized call. It uses the
source inputs, trace coverage, cache provenance and separate runs of the
operands, body and cleanups. These are conditions to prove for an actual
translation. A concrete example shows they can hold together. The final
audit reproduced every selected statement and its kernel dependencies.

Keep strict B open. The 189 open model obligations, the production observer
and the 28 production proofs are separate from these results. The existing
external interface still permits interpretations that do not describe the
installed Rust, Odin or host operations. No new trust assumption was made.
The best use of these checks is to rerun the relevant examples and proof
controls as the compiler evolves. Revisit universal correctness when
there is a practical independent interpretation of those operations.

## Reassessment after Step 8

The latest local measurement used macOS ARM64. Of the 1,462 selected
native tests all passed, including 1,123 release-selected methods. No
selected method needed a retry. The command matrix has 112 successful
cells and eight expected option rejections. The [baseline](../practical/baseline.md)
records all 94 rule links, 437 of 626 scoped obligations proved, and the
same 17 verified and 35 unsupported project replays. The executable
campaigns increased our ability to catch incorrect behavior. The general
proof counts did not move. The fresh project replay is separate from vet.

Two defects point to a good first target for Step 9. The checker lost
useful information by merging complementary surviving owners too soon.
In a bounded loop it could also drop one continuing path entirely. A
program can expose the latter even when its main procedure never calls
that function. The [regressions](../../tests/test_practical_bounds.py)
cover both branch orders, cleanup, views, callbacks and known-length
loops. The [mutation witnesses](../practical/mutations.json) show that
reintroducing either defect breaks a check.

1. State a path coverage lemma for the join. Every concrete continuing
   path must be represented after the join, including a widened slot.
   State whole-owner permissions separately from permission to read.
2. Lift this invariant to a known-length loop. Cover zero iterations,
   the final iteration, continue, break and deferred cleanup. Relate the
   statement to the actual compiler's result and diagnostic sites.
3. Use a separate executable counterexample for each premise, then
   connect that model proof to a [production obligation](conditional-step-b.md#proof-inventory).
   Move on to evaluation order and control flow once the connection is
   explicit. Reserve fresh incorrect translations for future measurements.

The proof inventory still contains 189 open model obligations and the
separate production construction plus 28 proof slots. These inventories
measure different things. The strict production target also needs an
independent interpretation of the external operations. The practical
checks establish no universal theorem about all valid Thor programs.
The new CI workflow awaits hosted execution.
