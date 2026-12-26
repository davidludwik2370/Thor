# Step 9 proof list and completion criteria

[Roadmap](practical-roadmap.md) · [Tracker](step-b-progress.md) · [Production obligations](conditional-step-b.md#proof-inventory)

Scope set before the 9.1 pilot, 2026-12-26. The estimates below are
initial planning ranges in active hours. Review the remaining estimate
after 9.1 and every 10–15 hours. Reassess at 100 hours before committing
more time. Record any scope changes here and keep the original requirements.

## Reassessment after 9.1

**9.1 complete on this Mac, 2026-12-26.** [Results, assumptions and
remaining implementation links](../practical/ownership.md). The pilot checked
48 general lemmas and 24 instance and counterexample declarations. It also
replayed the 1,224-program product and both incorrect joins. The original
requirements below are unchanged. None of the 28 production proof slots
has been closed by the pilot.

The first checkpoint took about 35 minutes elapsed, including a separate
TLS color fix. The initial 8–15 hour allowance was much too high. The
existing storage, access, receipt and report definitions could be imported
directly. Their clean dependency build overlapped compiler comparisons.
Reuse this approach for 9.2. Start from general capture rules and compare
their ordered events with the source generator and the actual emitted Odin.

| Remaining scope | Revised active hours | Main uncertainty |
| --- | ---: | --- |
| 9.2–9.3 | 2–6 | Captures across abrupt exits and named-result reloads |
| 9.4–9.6 | 7–18 | Host observations, dependent instantiation and ambiguous resolution |
| 9.7–9.9 | 8–20 | Real key inputs, output correspondence and interrupted delivery |
| 9.10 | 3–6 | Composing the actual hypotheses and checking stale evidence |
| **Total remaining** | **20–50** | Review after 9.3 or ten active hours, whichever comes first |

This planning range is provisional after a single pilot. The original
under-100-hour target still looks feasible for the fixed list. It does
not budget for full Rust or Odin semantics, proving arbitrary source
correspondence or closing strict B. Keep the 100-hour reassessment point.

## Reassessment after 9.3

9.2 and 9.3 together took about 20 minutes on this Mac while sharing
the same dependency build. [Proofs and observations](../practical/selected.md)
include 46 additional checked declarations and 82 cold/warm command pairs.
The delivery comparison revealed a model error. Native scalar returns
snapshot the value while promoted named results reload the slot. The
pre-specialization convention matters even when the final result is scalar.

The revised working estimate is **2–5 active hours remaining** for 9.4–9.10.
Allow 40–100 minutes for scheduling and calls, 45–110 minutes for cache,
expression and delivery checks, and 35–90 minutes for the final audit.
Long native campaigns and a clean dependency build can run concurrently.
This range assumes continued reuse of the existing source rules. It may
grow if a compiler defect requires fresh comparison binaries. Reassess
after 9.6 and again at 9.9. The 100-hour stop for reassessment still applies.

## What counts as complete

Each numbered item is a mathematical claim to check in Lean. Each part
also has an executable exit test against the ordinary compiler. For each
claim publish its exact theorem, assumptions and domain, the relevant
compiler code, an independent positive case, a discriminating negative
or counterexample and its connection to the named production obligations.
Audit theorem dependencies without admissions, new axioms or circular
assumptions. Exercise each material premise with a counterexample when
dropping it changes the result. Keep known unsupported forms explicit.
If a test uncovers a bug, fix it, preserve the reproducer and repeat the
affected checks. Record every unproved implementation connection. Do not
close a production slot on the strength of a conditional lemma or test.
Keep the existing search limits. Track cost and include a reassessment
after the pilot.

## 9.1 Ownership, aliases and memory safety · 8–15 hours

1. **Path coverage.** For arbitrary branch alternatives grouped by continuation,
   prove the two-slot join retains a representative for every input, including
   paths merged into an occupied second slot. Establish coverage of the
   ownership facts for the widening used, including live, dead and absent.
2. **Permission and aliasing.** Prove path-sensitive selected reads require
   evidence on each selecting path. Distinguish readability from permission
   to release or transfer the whole owner. Show that a later release or
   generation change invalidates old evidence, including a derived view
   passed to a caller or callback. Carry the surviving owner or failure site.
3. **Iteration.** Lift coverage through arbitrary known trip counts including
   zero, the last iteration, normal fallthrough, continue, break, return and
   deferred cleanup. Keep loop targets and return continuations distinct.
   Carry the obligations of earlier iterations through the next head.
4. **Source and report.** Connect the above results to the existing lifetime
   rules and a sufficient condition for a sound verdict or located failure.
   Exhibit concrete counterexamples to dropped paths, stale aliases, wrong
   permission, premature cleanup and lost or misattributed diagnostics.

Exit requires independent finite comparisons plus actual accepted and rejected
Thor programs, both branch orders, continuation paths, callbacks, replacement,
whole versus borrowed storage, cleanup and original source locations. Recheck
the Step 6 product and the two earlier incorrect joins. Trace the remaining
links to `coverage.agreement`, `commands.valid`, `commands.invalid` and
`commands.vet`. Reassess before starting 9.2.

## 9.2 Evaluation order · 4–7 hours

1. Prove sequential capture evaluates each operand once in source order,
   with no later effects after an abrupt exit.
2. Prove destination capture survives a later change of base or index,
   including overlapping writes resolved in assignment order.
3. Prove an indirect target is captured before a mutating argument and
   that unselected lazy operands emit no effects.

Exit requires source, ordinary execution and standalone Odin ordered traces,
including duplicate, omitted, reordered and prematurely hoisted effects.
Link to `commands.valid` and `link.emitted`.

## 9.3 Control flow, cleanup and returns · 5–9 hours

1. Prove selected branches and switch arms propagate the intended labeled
   exit through nested scopes.
2. Prove registered cleanups run once in reverse order on each normal or
   escaping path, with captures evaluated at the correct point.
3. Prove unnamed return snapshots and named result reloads preserve the
   specified values and ownership after cleanup.

Exit requires nested early exits, labeled breaks, conditional registrations
and independent cleanup traces that distinguish reversed order, wrong
capture and wrong surviving owner. Link to `commands.valid` and `commands.run`.

## 9.4 Compile-time execution · 6–10 hours

1. Prove dependency-respecting schedules of independent pure work preserve
   results, including sharing of one required computation.
2. Prove required host observations are preserved in the specified order
   and incompatible snapshots cannot be silently mixed.
3. Prove reconstruction preserves the observed value and separates owned
   runtime instances. Preserve a required failure at its original site.

Exit requires staged and runtime comparisons under each supported policy,
with changed dependencies, repeated use and a required failure. Link to
`coverage.classified`, `coverage.agreement` and `commands.valid`.

## 9.5 Generic calls and callbacks · 6–12 hours

1. Prove instantiation preserves declared binding identities and dependent
   default substitution under well-scoped actuals.
2. Prove callback identity and argument capture survive specialization,
   forwarding and runtime selection.
3. Prove result packing preserves the selected calls' owned results and
   borrow restrictions under composition.

Exit requires unrelated specializations, aliases, defaults, multiple
results, runtime and compile-time callbacks, with wrong binding, target
and ownership controls. Link to `coverage.grounded` and `commands.valid`.

## 9.6 Type selection · 5–10 hours

1. Prove a selected overload satisfies the use-site constraints and has
   the required precedence under the modeled candidate rule.
2. Prove ties without a winner and unsatisfied constraints lead to the
   prescribed refusal at the use site.
3. Prove unevaluated type queries do not execute operands and preserve
   the selected type under the resolved substitution.

Exit requires declaration-order permutations, ambiguous and unsatisfied
calls, queries with observable operands and diagnostic spans. Link to
`coverage.faults`, `coverage.agreement` and `commands.invalid`.

## 9.7 Cache correctness · 4–7 hours

1. Prove equality of the reviewed key inputs preserves the corresponding
   fresh computation under fixed dependencies.
2. Prove accepted decoded payloads preserve results, effects and mapped
   diagnostics. A mismatched dependency or invalid payload cannot earn reuse.
3. Prove publication selects one complete result or a fresh fallback
   under the stated storage model.

Exit requires cold/warm comparisons with source, option, dependency and
payload changes plus interrupted publication. Link to `link.services`,
`commands.valid` and `commands.invalid`.

## 9.8 Individual transformations · 5–10 hours

1. Prove a checked negative-index translation preserves base and bound
   evaluation, normalization and the in-bounds value or checked stop.
2. Prove the string repetition doubling recurrence produces the specified
   count, including zero and both operand orders, within its size limits.
3. Prove composition of a checked expression with an enclosing local
   declaration preserves observable effects and value at that use.

Exit requires original and unchanged emitted Odin comparisons, altered
operands, a wrong recurrence and rejection of a mismatched translation
record. Link to `link.emitted`, `commands.locals` and `commands.valid`.

## 9.9 Delivery and deployment · 4–8 hours

1. Prove the modeled publication trace identifies the same output at
   success and launch, preserving arguments and child status.
2. Prove the permitted vet edit projection preserves untouched sources
   and is stable on reapplication across the selected configurations.
3. Prove missing, stale or wrong-attempt receipts cannot justify a
   successful delivery under the stated host conditions.

Exit requires native build/run, failed output and repeated vet edits,
including changed configuration and stale-receipt counterexamples.
Link to `link.returned`, `commands.build`, `commands.run`,
`commands.edits` and `live.consistent`. List external interpretation gaps.

## 9.10 Final audit · 4–8 hours

1. Check the composed implication for the selected results using their
   actual premises. Prove the projection back to each required conclusion.
2. Audit the kernel dependencies, hypotheses, named production links and
   non-vacuous witnesses for each part. Reject missing, stale and
   substituted proof records.
3. Rerun the independent compiler comparisons and newly reserved mutations.
   Reconcile the test and proof inventories and report remaining gaps.

Exit requires a reproducible clean audit with separate totals for general
lemmas, bounded results, executed examples and open production obligations.
Explicitly reassess the original guarantee and whether strict B can reopen.
The nine-part proof plan plus final audit is estimated at 51–96 hours.
Universal compiler correctness has its own [strict criterion](b10/README.md).

## Reassessment after 9.6

The existing compositional calculus supplied the key selection, control
and publication premises. Reusing it was substantially faster than building
another evaluator. The 9.2–9.6 audit checks 99 declarations and 288 fresh
cold/warm pairs, plus 48 same-path observations. Allow roughly 1½–3 more
active hours including isolated builds and the parallel release campaign.
Timing depends mostly on native test and rebuild speed. Keep the original
scope and distinguish exact model checks from implementation links.


## Reassessment after 9.9

The eight follow-on parts used the existing Lean definitions and ran 375
new pairs plus 83 direct observations. All four predictions frozen before
the final audit distinguished the held-out builds on both histories.
Keep the scope fixed. The audit should take roughly 1–2 more active hours,
primarily the fresh compiler replay and isolated source rebuild. Compose
the selected implications on shared heaps, calls, traces and edited inputs.
There is no evidence here that the external interpreter gap has closed.

## Reassessment after 9.10

**Complete on macOS ARM64, 2026-12-26.** The follow-on work took about
1 hour 34 minutes elapsed after the pilot. The clean Lean build and the
compiler campaigns ran concurrently. Reusing the existing definitions and
testing their premises directly saved most of the initial allowance. This
timing measures completion of the selected list under those premises.

* [Joint implication and projections](../practical/proofs/Joint.lean).
  [Nonempty example and controls](../practical/proofs/JointChecks.lean).
  The ranking case also works with concrete grades, independent of any
  caller-supplied frontend environment.
* [Inventory and assumptions](../practical/selected.md). The clean rebuild
  reproduced the full names, signatures and axiom dependencies of 168
  general lemmas and 62 case declarations. The concrete ownership oracle
  agreed on 2,789 rows. No proof depends on an admission.
* [Compiler comparisons](../practical/selected-runs.json). All 375
  additional cold/warm pairs and 83 direct observations passed. The four
  new held-out differences appeared exactly as predicted. The [extended
  replay](../practical/release.json) also passed generation, 1,170 differential
  pairs, 170 rewrite pairs, 380 bounded pairs, the original variant panel,
  and both reductions. The clean control was rebuilt separately for the
  variant panel. Its binary identity and temporary output paths can change.
* The audit corrected the formal return convention and the standalone
  runner's handling of packaged imports. It called for no additional
  compiler changes or search budget increase. The [proof inventory for
  production](conditional-step-b.md#proof-inventory) is unchanged. The
  [roadmap assessment](practical-roadmap.md#reassessment-after-step-9)
  explains why the strict proof-only gate must stay open.
