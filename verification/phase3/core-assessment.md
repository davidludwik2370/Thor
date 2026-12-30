# Verification of the two models and the production compiler

2026-12-28 UTC · macOS ARM64 · Thor 0.41.12

**Campaign complete.** See the [before and after comparisons](../practical/disagreements.md)
and [final assessment](../practical/disagreements.md#what-the-five-stages-established).
The original proposal below kept the production compiler fixed during the
assessment. The subsequent repair work was authorized separately. It kept
the analysis limits and the production proof assumptions unchanged.

**Original recommendation.** Start with a 24–48 active hour investigation and test
campaign. First expose discrepancies that existing passing tests already
document. Then prove one reusable rule across both models and check the
corresponding production behavior. Keep the normal compiler, its search
limits and its dependencies unchanged. Fixes to production code would be
separate work.

## What would count as two verified cores?

Use the [source interpretation](P3FinalSource.lean) and the
[recursive judgments](P3GeneralSpecComposition.lean) as the source of
truth. State a separate translation algorithm or transition system with
independent target semantics. Prove the following in Lean.

1. **Language.** On the published domain, every request has a grounded
   reading. Account for static divergence, preserve mandatory faults and
   prove agreement on the permitted behaviors across readings. Show that
   the rules admit real programs and reject the intended counterexamples.
   Human review still decides whether the rules describe the intended
   language. Agreement allows specified nondeterminism.
2. **Implementation model.** Derive selections, types, call targets,
   effects, ownership facts and output from the input. Every stage preserves
   the invariants required by the next. Establish progress and termination
   under the published compilation conditions, including for all valid
   inputs. A relation which permits no output for a difficult input fails
   this test.
3. **Relationship.** For every valid input the model delivers well-formed
   target code. Relate both executions in every permitted calling context.
   Preserve the interface, values, observable effects, traps, divergence
   and required alternatives. Prove required rejections separately.
   A memory safety claim additionally needs a sound source analysis.
   Keep separate claims for actual build/run delivery, vet verdicts and
   edits across configurations.

There is substantial reusable work. [ThorExtension.correct](../../proofs/ThorExtension.lean#L184)
handles arbitrary nesting of its resolved constructors. Its [call model](../../docs/validation/translation-extensions.md)
uses supplied candidates and restricted word arguments. The wider
[program rules](P3GeneralSpecProgram.lean) require linked bodies, a
compile-time schedule and mandatory checks. For example,
[Functions.obligations](P3GeneralFunctions.lean#L125) requires evidence
about reachable bodies. A result derived from those obligations cannot
by itself establish that the checker always supplies them. The
[joint proof](../practical/selected.md#910-composition-and-limits)
also takes individual runs as premises. Connecting these representations
requires new definitions and proofs. There is no single complete second
compiler in Lean waiting for its last proof.

## How narrow can the assumptions get?

| Claim | Trusted inputs or remaining work |
| --- | --- |
| Mathematical compiler | Lean kernel and reviewed logic, intended meaning of the specification, separately specified Odin primitives, ABI, host and library contracts on their stated domains. No Rust correspondence premise is necessary for a theorem solely about this model. |
| One independently validated translation | Derive the source meaning and actual Odin meaning independently from the same request and observed files. Trust faithful capture, the proved checker's execution and the external semantics. Check every hint. The Rust producer could be wrong and its output refused. This route can remove trust in Rust's translation decisions for an accepted result. |
| All ordinary translations from unchanged Rust | Still need evidence that real files, bindings, types, passes, helpers, cache histories, diagnostics and delivery refine the model on **every** applicable invocation, including unsuccessful ones. Sampling cannot remove these obligations. Assuming that agreement would assume away precisely the bugs at issue. |

[ThorWhole.sound](../../proofs/ThorWhole.lean#L197) is a useful precedent
for the second row. Its [reader and delivery limits](../../docs/validation/translation-model.md#whole-project-acceptance)
still apply. A receipt for one saved file cannot establish what a separate
build compiled. If an intermediate decision is unavailable, check an
observable consequence or mark it unobserved. Never import the compiler's
answer as an oracle. Ordinary users need no Lean installation for off-line
checks. There is no added normal build or executable work.

The existing [production handoff](conditional-step-b.md) remains open.
Neither a model theorem nor these experiments supply the independent
external binding, observer or 28 production proofs.

## Findings from the local audit

### Concentration of open work

I joined the [94 rules](../../docs/semantics.json) to the
[correspondence routes](../../docs/validation/translation-correspondence.json).
Each of 189 open items has two or three assigned dependencies. They use
43 distinct dependency names. Six frequently shared ones are particularly
useful together.

| Dependency | Distinct rules referencing it |
| --- | ---: |
| Runtime ownership | 38 |
| Call dispatch | 35 |
| Storage identity and permissions | 31 |
| Value types and conversions | 24 |
| Control flow | 22 |
| Static ownership contracts | 13 |

Their union touches **73 rules and 117 open items**. Only 45 of those
items list all their dependencies within the six. For 15 rules every
open item falls within the group. These are planning links.
They give no proof credit. The six include every listed dependency of
ten contract rules, defer, exits, typed loops and two switch rules. They
miss important issues such as cache inputs and vet edits.

To reproduce the counts, expand each route over its rules and each field
other than `rules`. Check key equality with the pairs of rule ID and
`open` key from the language inventory. Count distinct IDs for each
dependency, intersect each item's dependencies with the six above and
test subset inclusion separately.

### Current compiler observations

I rechecked the 29 open source comparisons in the latest local Phase 3
log. These are selected fixtures, separate from the 52 project replays.
The [existing tests](test_pilot.py#L1665) deliberately preserve several
current rejections. A passing test for a known discrepancy must count as
an outstanding disagreement until the intended behavior is established.

| Family | Built and matched Odin output | Rejected by both build and vet |
| --- | ---: | ---: |
| Mixed contract calls | 6 | 4 |
| Product returns | 6 | 12 |
| Nested field address | 1 | 0 |

The four row cases are `growth`, `list`, `projected` and `table`.
The product cases are the 11 entries in [RESULT_SLOTS](test_pilot.py#L1755)
and [handoff](fixtures/contract-product-handoff/main.thor). Ten failed
in the procedure body, one on replacement through a caller's field and
one when forwarding a taken argument alongside a borrowed result.
These are limitations relative to the scoped ownership rules. They are
neither 16 independent root causes nor evidence of memory corruption.
Of the 13 accepted cases, vet reported 12 safe and one undetermined
(`inline-field-address`).

I used fresh temporary projects and the worktree's release binary
(`b5a17283b406892e44801636980fc3d982c2e6f71d3bcf9a9185494924dc3e94`).
Run default `build`, execute successful builds and run
`vet --diagnostic-format=json`. Compare to Odin dev-2026-10:8169255b9
on the same bodies with the static contract lines and `#ro` removed.
Use index 1 in place of -1 for the known two-element array. All 29
reference programs ran. Matching output alone cannot validate permissions
or cleanup.

I also reran seven historical examples with one control each. The
[examples and inputs](README.md#open-compiler-bug--fixed-capacity-result)
are in the Phase 3 notes, including the [generic query](README.md#open-compiler-bug--type-parameter-inside-a-return-query).

| Probe | Observation |
| --- | --- |
| Two type-only contexts | A nested `#run` executed the deliberate panic in both `size_of` and `result_type_of`. Reproduced with `check --comptime=required`, default `build` and default `vet`. Removing the directive passed. [Type-only operands should remain unevaluated](../../docs/comptime-modes.md#eligibility-and-runtime-behavior). |
| Call returning an argument pack | `check` rejected the type query for `add(zip(1))` and accepted the ordinary call. |
| Spread on the intrinsic itself | `check` accepted both the prohibited outer spread and its ordinary single-argument control. |
| Generic return query | `check` diagnosed an undeclared type parameter. The explicit integer return type passed. |
| Fixed-capacity result | `run --comptime=required` produced `2 4 1 2` for the ordinary call. Explicit `#run` failed during result serialization. |
| Selected import and sibling declaration | `run` resolved the call to the sibling integer. A file-private alias printed `3 7`. |

The most instructive example is [Placement.skipped](P3GeneralPlacement.lean#L112).
It already proves that a modeled path containing an unevaluated edge
selects the inactive continuation at **any** depth. An explicit
[forced-call example](P3GeneralPlacementCases.lean#L34) exercises the same
rule. The missing evidence concerns the path and the actual jobs launched.
Repeating the abstract proof would leave the observed failure untouched.

These examples were chosen because they had known discrepancies. They
cannot estimate defect prevalence. The prior [recorded campaigns](../practical/replay.md)
also passed their consistency check. Rechecking saved reports does not
rerun the release suite.

## Proposed first 24–48 active hours

| Order | Work | Hours | Exit condition |
| --- | --- | ---: | --- |
| 1 | Record disagreements separately from test pass counts. | 2–4 | Each known case has an independent expectation, observed result, source rule and control. Distinguish model gaps, unsupported operations, incorrect acceptance, false refusal and wrong behavior. A changed result requires review. |
| 2 | Check staging and type-only contexts. | 4–8 | Derive the unevaluated edge from original query syntax and connect it to the existing skip theorem. Generate queries inside defaults, callbacks, short-circuit expressions and generics. Test that a would-be panic is skipped, a wrong type still fails and a reached control evaluates. Compare cold, warm and edited histories. |
| 3 | Connect one cross-feature ownership rule to real results. | 8–16 | Start with [mixed return ownership](fixtures/contract-product-handoff/main.thor). Prove transfer, alias invalidation and view identity through the same call, result slots and unwind. Independently test both branch outcomes, swapped fields, shallow copies, deferred cleanup and replacement. Include invalid twins checked without execution. A safe verdict needs evidence and a leak stays separate. |
| 4 | Exercise the boundaries a model-only proof misses. | 6–12 | Compare build, run, unmodified standalone Odin and vet under the applicable profiles. Change a sibling file, dependency, option or callback candidate at a time. Compare reused and clean builds. Check original diagnostic locations and vet edits across configurations, including a second application. |
| 5 | Test the tests and reassess. | 4–8 | Freeze new cases before scoring. Try withheld incorrect outputs, proof premises and decision records without changing Rust. Require the intended witness, minimize failures, preserve seeds and record blind spots. Injected output tests do not measure detection of real compiler changes. |

Count independently resolved disagreements, new reproducible failures,
incorrect outputs caught, unsafe cases incorrectly called safe, false
rejections, unexplained abstentions and the fraction of cases with a
genuinely independent expectation. Keep profiles and cache histories
separate from distinct programs. Use small deterministic checks per edit,
rotating withheld programs on longer runs and the existing memory limits.
Prioritize wrong output, false safety and unintended host effects over
acceptance breadth. Stop expanding a model when it only proves another
version of an assumed decision. Reassess after steps 2 and 3.

## Larger effort estimate

These are planning scenarios in active engineering hours, with low
confidence beyond the pilot. They exclude production repairs and proving
the native toolchains. They are not measured proof rates.

| Additional mathematical work from today's baseline | Planning range |
| --- | ---: |
| Source coverage, agreement, intentional error rules and nonempty examples | 80–200 h |
| Coherent implementation model including complete frontend decisions, representation, staging, runtime and delivery | 120–400 h |
| Compositional preservation, successful translation, rejection and independent target semantics | 150–500 h |
| Separate soundness work for checked functions, vet reports and edits, plus integration audit | 50–200+ h |

The first three rows suggest **350–1,100 hours** for an ambitious
translation-only model, or **400–1,300+ hours** including the companion
claims. Do not add the pilot twice. The estimate assumes reuse of the
resolved proofs, a common representation across passes, and a fixed
contract for inherited Odin operations. It allows several rounds of
proof and revision across the 41 families and shared mechanisms. Earlier
[selected proof timings](practical-proofs.md#reassessment-after-910)
covered small lemmas with supplied premises. Removing those premises is
the largest uncertainty. If the pilot requires a new language-wide
representation, or a currently admitted program refutes a rule, re-estimate
before extrapolating. No finite completion estimate for the unchanged
physical compiler follows from these ranges.
