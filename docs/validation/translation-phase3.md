# Production verification, phases 3–5

[Goal and assumptions](translation-boundary.md) · [8.13](translation-813.md) ·
[Checkpoint](translation-progress.md) · [Reviewed baseline](../../verification/part_c/README.md) · [Work and gaps](../../verification/phase3/README.md)

For every valid Thor program and admitted invocation, the ordinary shipped
transpiler must deliver Odin preserving specified behavior. It must also
refuse mandatory errors at appropriate source locations. Termination of
required compile-time work and the published environmental preconditions
apply. Trust the specified Rust and Odin toolchains. Correctness of Thor's
own Rust and Odin code remains an obligation.

<!-- practical-9-rest -->
## Practical verification · Step 9.2–9.10

2026-12-26 18:33 UTC · [Step 9 proof list and completion criteria](../../verification/phase3/practical-proofs.md) · **100%** of Step 9 · Estimated active time remaining **0 minutes**.

[Practical Step 9 is complete](../../verification/phase3/practical-proofs.md#reassessment-after-910). A clean Lean rebuild reproduced [168 general lemmas and 62 concrete checks](../../verification/practical/selected.json). The ownership oracle matched 2,789 finite rows. The [extended replay](../../verification/practical/release.json), [375 extra cold/warm pairs, 83 direct observations and four new altered compilers](../../verification/practical/selected-runs.json) passed. All 101 focused regressions and 30 final inventory and replay tests passed, with overlapping coverage. The [scope and reassessment](../../verification/phase3/practical-roadmap.md#reassessment-after-step-9) leave the 189 model obligations, external interpretation, observer and 28 production proofs open. This is the final practical milestone.

The percentage measures ten equal milestones, with partial credit for checked subclaims. Production correctness remains a separate open obligation. Local macOS ARM64 only.
<!-- /practical-9-rest -->

<!-- practical-9-1 -->
## Practical verification · Step 9.1

2026-12-26 16:56 UTC · [Step 9 proof list and completion criteria](../../verification/phase3/practical-proofs.md) · **100%** of the pilot · Estimated active time remaining **0 minutes**.

[9.1 results and limits](../../verification/practical/ownership.md) · [Checked inventory](../../verification/practical/ownership.json) · [Reassessment](../../verification/phase3/practical-proofs.md#reassessment-after-91). Lean checked 48 general lemmas and 24 concrete declarations. All 2,789 finite comparisons, 380 cold/warm compiler pairs over 1,224 programs, both altered joins and the focused regressions passed. No search limits changed. A stale input can still stop vet at a checked helper’s entry before it has a trace for the actual read. No production slot was closed.

The initial 9.1 estimate of 20–50 more active hours is historical. See the latest Step 9 checkpoint above.

The percentage measures pilot milestones. Production correctness remains a separate open obligation. Local macOS ARM64 only.
<!-- /practical-9-1 -->

<!-- practical-4-8 -->
## Practical verification, Steps 4–8

2026-12-26 07:59 UTC · [Roadmap](../../verification/phase3/practical-roadmap.md) · **Step 8 · 100%** · Estimated time remaining **0 min** for this step and **0 min** through Step 8.

4. [Independent comparisons](../../verification/practical/comparisons.md) passed 1,170 cold/warm pairs before and after the fixes. All 23,040 Thor output rows and 1,920 independent Odin rows matched. Unsupported flags and undetermined vet results are counted separately. The earlier optimized diagnostic failure reproduced.
5. Complete. [Equivalent programs and controls](../../verification/practical/comparisons.md#step-5--rewrite-side-conditions) passed 170 pairs and 6,640 expected observations, including all 21 pairs of rules and four counterexamples.
6. Complete. [1,224 bounded ownership cases](../../verification/practical/bounds.md) passed on all five profiles with both cache histories. Of the distinct cases, 288 must execute both routes and 936 must be rejected. No search limits changed. The ordinary Mac shell command confirmed both compiler fixes.
7. Complete. [Mutation controls](../../verification/practical/mutations.md) caught four of the initial five incorrect compilers. Added repetition probes caught the survivor. All three reserved changes were detected, the comment control matched and no change was unbuildable or inconclusive.
8. Complete. [Fast and release checks](../../verification/practical/replay.md) passed, including fresh diagnostic and value replays. [Six reports](../../verification/practical/release.json) were reconciled with raw observations. All 1,462 selected native tests passed without retries or skips, including 1,123 release methods. The mode matrix has 112 passes and eight expected option rejections. The Lean audit checked 4,283 theorem entries. All 405 comparisons agreed. Fresh and saved project replays agreed on 17 verified and 35 unsupported. [Next step and limits](../../verification/phase3/practical-roadmap.md#reassessment-after-step-8). No universal proof claim or change to proof counts.

Estimates cover implementation and local validation. Percentages refer to the current task, never a share of language correctness. This run uses macOS ARM64 only.
<!-- /practical-4-8 -->

<!-- practical-step-3 -->
## Step 3 — compositional program generation

2026-12-26 06:19 UTC · [Roadmap](../../verification/phase3/practical-roadmap.md) · **5/5 checkpoints complete (100%)**. Estimated active time remaining **0 min**.

1. Scoped generation to typed calls, ownership and aliasing, evaluation order and early returns.
2. Implemented deterministic trees, both input routes, finite effect traces, lifetime checks, native allocation tracking, seed replay and a batched compile-time observer.
3. Classified missing cleanup, released reads and results, type errors and scope errors independently. Seed 0 exposed an optimized build diagnostic mismatch. A hand reduction and direct Odin comparison isolated an unsupported build flag passed to the auxiliary check.
4. Corrected the auxiliary option filter. The original seed and its six-line reduction now report the scope error under optimization. All 82 focused tests and 84 audit tests passed. Verified both failure and success from a project with the ordinary `~/Thor/thor` command. Fresh and saved replays agree on 52 projects (17 verified, 35 unsupported).
5. All 7,680/7,680 route observations and 600/600 expected rejections matched across 40 Mac configurations. [Results and reproduction](../../verification/practical/generation.md) · [Machine evidence](../../verification/practical/generation.json). Lean checked 4,283 theorem entries and 604 structure constructors. All 405 compiler comparisons agreed. All 1,462 selected native methods passed on the first run. Of 120 command cells, 112 passed and eight were expected unsupported vet options. Two captures of the refreshed [baseline](../../verification/practical/baseline.md) matched byte for byte.

The original test draft placed one cleanup diagnostic one line too early. Corrected the expected line against the source and verified that the diagnostic survives alongside the scope error. The Part C review digest is now `8f3f10afd23adbd70c40d2bef3cfc5dae6f40a0b8b08b8d8dbccddbbac744e06`. The initial Step 2 capture remains under `dist/validation/practical-step2/first-baseline.*`. Raw Step 3 evidence is under `dist/validation/practical-step3/`. This run covers macOS ARM64 only. Step 4 is next.

Progress measures this task only. The conditional statement and strict production gate remain unchanged.
<!-- /practical-step-3 -->

<!-- practical-step-2 -->
## Step 2 — measurable verification coverage

2026-12-26 05:14 UTC · [Roadmap](../../verification/phase3/practical-roadmap.md) · **5/5 checkpoints complete (100%)**. Estimated active time remaining **0 min**.

1. Reconciled 94 rules in 41 families, 332 contexts and 614 links.
2. Linked 51 joint exercises across all 41 families and seven interaction areas. Selected 1,462 native methods plus 11 archival exclusions.
3. Fresh and saved replays agree on all 52 projects (17 verified, 35 unsupported). All 17,280 runtime observations matched. Of 120 command cases, 112 passed and 8 were expected unsupported vet requests.
4. All 1,462 selected methods have passing outcomes. The initial run had one stale extension count, followed by a complete 7/7 module rerun. All 84 audit and accounting tests passed. Lean checked 4,283 theorem signatures and 604 constructors. All 405 compiler comparisons agreed.
5. Published the [baseline](../../verification/practical/baseline.md), [machine evidence](../../verification/practical/baseline.json) and [query instructions](../../verification/practical/README.md). A second capture reproduced both files byte for byte. Negative checks rejected a missing mode, a changed outcome and a missing project explanation.

All 94 rules have a passing linked test. The dedicated command matrix targets 20 rules in 12 families. Joint exercises cover 67 rules in 35 contexts. Of 626 scoped model obligations, 437 are proved and 189 remain open. Every rule has open work. No release approval or universal production proof follows.

The review corrections cover the qualified builtin pointer, output filename selection and runtime rendering projections. Updated Part C review digest `7d93226b53362b577737792f8796fd72d572bd4daed56ea3a66890134bb028fe`. Raw Mac evidence is under `dist/validation/practical-step2/`, including the original native report and `repeat.json`. Only macOS ARM64 was exercised.

Progress measures this task only. The conditional statement and strict production gate remain unchanged.
<!-- /practical-step-2 -->

<!-- practical-step-1 -->
## Step 1 — conditional Step B

2026-12-26 04:08 UTC · [Nine-step roadmap](../../verification/phase3/practical-roadmap.md) · [Proof inventory](../../verification/phase3/conditional-step-b.md) · **Step 1 complete, 4/4 review checkpoints (100%)**. Estimated active time remaining for Step 1 **0 min**.

1. Reused the checked implication for one fixed set of external meanings. No new trust or Lean axioms.
2. Saved the revised roadmap, scope, acceptance criteria and restrictions.
3. Mapped the shared observer, 28 open proofs and nine priorities. All 104 focused tests passed.
4. Rechecked 380 pinned compiler inputs, six binding reviews, 374 statement modules and 22,380 theorem declarations with dependencies across 648 modules. Seven altered statements rejected. Strict gate refused production approval as expected. Focused Mac validation only. The longer general workbench was stopped before finishing unrelated example checks.

Local evidence for Step 1 is in `dist/validation/phase3-proof-sheet/conditional/{focus,tests,strict}.log`.

Strict B10 stays open at 3/5 milestones. No production proof or ETA. The previous investigations below are historical.
<!-- /practical-step-1 -->

## B10 — minimum proof-only handoff

<!-- ir-review -->
2026-12-26 03:14 UTC · [Lower-level assessment](../../verification/phase3/b10/lower-level.md) **5/5 (100%)**. Estimated active time remaining **0 min**. Finished before the 06:53 UTC cap.

1. Identify usable models and preserve exact inputs — done.
2. Inspect the actual release representation — done.
3. Test scalar parsing and vet classification — done.
4. Test effectful code and coverage limits — done.
5. Reassess strict B and check the evidence — done.

Completed in about 21 minutes, below the cap. The optimized parser and vet region support focused checks. The whole release and host effects still lack adequate semantics. Replayed 29 checks and four negative controls, checked 90 native builds and passed 102 focused tests. The production gate still refuses completion. Strict B10 remains 3/5 by milestones. No full Step B ETA.
<!-- /ir-review -->

<!-- extraction-review -->
2026-12-26 02:51 UTC · [Extraction assessment](../../verification/phase3/b10/extraction.md) **5/5 (100%)**. Strict B10 still **3/5**. C remains on hold.

| Step | Progress | Estimated active time left |
| --- | --- | --- |
| 1. Trust boundary | Done | 0 |
| 2. Rust extraction on Thor | Done | 0 |
| 3. Unsupported constructs | Done | 0 |
| 4. Minimum Odin contracts | Done | 0 |
| 5. Step B reassessment | Done | 0 |

Assessment complete. Six selected Rust definitions elaborated together. The parser and vet trials exposed missing translation support. All 33 Odin checks and 102 focused tests passed. The production gate still refuses completion. No reliable strict Step B ETA. Recommended next experiment, if approved, is capped at 2–4 active hours.
<!-- /extraction-review -->

### Earlier B10 checkpoints

2026-12-25 00:19 UTC · **B10 remains 3/5 (60% by milestone count). C is on hold.**

The [call and exit review](../../verification/phase3/b10/rules.md#rust-call-and-exit-rules) is complete.
Lean connects finite call derivations and checked source receipts to
the existing execution judgment under a proposed independent rule.
It preserves definedness and both possible and required traces across
matching source machines. A kernel check now derives a concrete exit
from the program bytes. The previous missing-step interpretation fails
for that example. An interpretation can still withhold execution of
the pinned application while meeting the pilot rules. The main wrapper
is recognized in isolation. Its effectful callee and the surrounding
crate still require independent semantics.

Local Mac verification checked 775 modules, 27,956 theorem declarations,
336 Lean controls and the same 29 slots. All 102 focused tests and
46 native cases passed. The 112 static comparisons matched rustc and
all seven altered call checkers failed controls. The release check
correctly refused completion. No compiler changes, new assumptions
or Windows connection.

**Earlier plan, since assessed** — carry the same independence check to the installed tool and
Odin job in B10.3. Require independent facts for actual input selection
and execution before applying a source rule. B10.2 still needs the full
Rust source and host behavior. The [artifact assessment](../../verification/phase3/b10/rules.md#artifact-assessment)
rules out relying on a build record alone. No reliable full B10 ETA.

**Exit test.** If C supplies the remaining witnesses and proves every
listed obligation with the definitions and assumptions frozen, does the
original user guarantee follow? Lean must check that implication. B does
not have to show that each obligation is provable.

[Audit result](../../verification/phase3/b10/README.md) · [Proposed independent rules](../../verification/phase3/b10/rules.md) · [Live status](../../verification/phase3/step-b-progress.md)

**The implication passes. The external selection does not.** The
implementation fixes how to use host and language judgments. It does
not yet determine which judgments describe the intended tools. Lean
proved that all six provider laws can survive a change that makes it
impossible to compile Thor's required entry. This is a gap in the formal
assumptions, with no finding about the behavior of the real toolchains.

| Step | Checked work | Status |
| --- | --- | --- |
| [B10.1](../../verification/phase3/audit/trust.md) | Classify external inputs, provider laws and Thor obligations. | Complete |
| [B10.2](../../verification/phase3/b10/HostRust.lean) | Select the physical tool, split script and application, derive execution and Cargo inputs. | Adapter checked. External host and Rust rules remain open. |
| [B10.3](../../verification/phase3/b10/TargetOdin.lean) | Share [native operations](../../verification/phase3/b10/InheritedOdin.lean), separate Thor obligations, tie the Odin job to the typed unit and link. | Adapter checked. External Odin rules remain open. |
| [B10.4](../../verification/phase3/b10/ProofHandoff.lean) | Prove slot equivalence and imply the independent guarantee with the same imports, one observer, all four recipes and 28 proof obligations. | Complete |
| [B10.5](../../verification/phase3/b10/review.json) | Check assumptions, dependencies, slots and controls. Freeze the conditional handoff and keep the release check closed. | Conditional audit complete |

The [updated plan](../../verification/phase3/b10/rules.md) follows the
actual build inputs before extending the Odin pilot. It requires a separate
consistency check and disallows choosing the interpretation while
proving the compiler. No additional assumptions have been adopted.
Keep C on hold. No theorem about the compiler has been exported.

## Step B completion audit

The [five-stage audit](../../verification/phase3/b-completion-audit.md)
proved that the strengthened production statement implies the independent
user guarantee for fixed reference rules. Ordinary builds and approved
vet edits now have a physical exit obligation. The audit is complete.
The production statement remains conditional until a reviewed external
interpretation is supplied. See the [current inventory](../../verification/phase3/production-inventory.json).

## B9.4 — external definitions and final audit

Keep the original [completion test](#b9--final-statement-before-the-proof).
Only the external tools and environmental prerequisites are trusted.
The actual compiler sources, their build script, generated code and
correctness on every admitted input remain proof obligations.

| Order | Work | Check |
| --- | --- | --- |
| a | Derive the deployment and locked Cargo inputs independently of the Thor judgment. | Check the published native host matrix, tool selection, resources, manifest, lock, configuration, workspace and build arguments. |
| b | Give the external operations the smallest independent contracts needed to state the theorem. | Distinguish undefined Rust, divergence and failure. Keep Odin acceptance, behavior and service separate. No successful Thor translation premise. |
| c | Assemble the declaration and audit the boundary. | Inventory every input and open proof. Check for empty domains, circularity and silent restrictions. Report any remaining definition work before C. |

The [B9.4c audit](../../verification/phase3/b9-environment.md#b94c-integrated-statement-and-audit)
found that the deployment and operation rules compose, but the
[declaration](../../verification/phase3/production-theorem.lean.in) still
needs an independent interpretation of the external primitives. The
standalone check fails on the unbound name `documented`. The
[inventory](../../verification/phase3/production-inventory.json) records
this separately from the observer and 27 proof slots. Keep the
proof-only gate closed until that input is fixed and the standalone
check passes. See the [tracker](../../verification/phase3/step-b-progress.md).

## B9 — final statement before the proof

**Completion test.** Replacing every remaining `sorry` with a valid
proof must establish the original production claim without changing the
meaning of any existing definition or bringing in another assumption.
C may introduce private definitions, intermediate representations,
lemmas and proof automation. They cannot change the public claim.

| Stage | Minimum work | Exit condition |
| --- | --- | --- |
| [B9.1](../../verification/phase3/b9-environment.md) | Fix the external trust boundary and connect the pinned sources, built image and execution. Reuse the existing station, native operations and command observations. | Definitions complete. Thor owes four new proofs covering the build, loaded bytes, defined Rust execution and agreement of observations. |
| [B9.2](../../verification/phase3/b9-environment.md#b92-statement-and-remaining-binding) | Rehearse the declaration with four correspondence, six source and eleven command duties. | Historical draft. Its two temporary bindings were superseded by B9.3. |
| B9.3a | Review the external assumptions and choose the smallest sound formulation. | Complete. Arbitrary machines can omit Cargo, substitute a loaded image or fail to answer every Odin request. The old conditional linking law permits all three. |
| [B9.3b](../../verification/phase3/b9-environment.md#b93b-independent-service-contracts) | State independent contracts for Cargo, Rust, the host, Odin and inherited operations. Include availability and behavior under the published prerequisites. | Definitions complete. The contracts can be checked independently of Thor and contain no translation or successful Thor build premise. |
| [B9.3c](../../verification/phase3/b9-environment.md#b93c-production-correspondence) | Connect the pinned revision and actual invocations to those contracts. | Six open correspondence duties cover the build, defined Rust execution, loaded bytes, complete observations, all service calls and the emitted Odin. |
| [B9.3d](../../verification/phase3/b9-environment.md#b93d-final-statement-audit) | Integrate and audit the theorem, including incorrect implementations, empty domains and circular dependencies. Produce the [machine-readable inventory](../../verification/phase3/production-inventory.json). | Statement assembled. Audit found an unbound independent toolchain interpretation. The completion test remains open. |

Fix the documented external semantics independently of the compiler.
Quantify over implementations meeting those contracts. Use observable
behavior, including progress and required choices, for toolchain correctness.
Thor must account for its own internal evidence. No proof may select the
meaning of an external language or a convenient implementation. This
supersedes the plan to supply two unexplained constants to the B9.2 draft.

**Earlier B9.3d result.** The [production declaration](../../verification/phase3/production-theorem.lean.in)
uses one [observer](../../verification/phase3/P3RevisionObserver.lean)
across all providers meeting the [external laws](../../verification/phase3/P3ExternalContracts.lean).
The observer and 27 proofs remain open, including one new obligation
to exercise valid and invalid build, run and vet inputs. Before C,
bind the external semantics independently and check the same declaration
without the local rehearsal input. The four B9.2 contact fields are
superseded. The [audit](../../verification/phase3/b9-environment.md#why-the-handoff-is-still-blocked)
explains why an arbitrary record or a proof-selected witness would fail
the completion test.

Leave the implementation proofs to C, including details of Rust execution
when needed. Do not build another interpreter just to state a relation.
Preserve mandatory rejection, standalone Odin with dependency paths,
ordinary build and run, vet and edits. A green inventory or successful
example is evidence only. Follow the [Step B tracker](../../verification/phase3/step-b-progress.md).

## Step B — statement of compiler correctness

Follow the [statement history](../../verification/phase3/step-b-progress.md)
and [dependency inventory](../../verification/phase3/claim-dependencies.md).
The [inner proposition](../../verification/phase3/P3FinalClaim.lean)
requires both a complete source interpretation and the existing command
guarantees for the same source and installation. B3 binds
[both inputs](../../verification/phase3/P3FinalStation.lean) independently
of the desired answer. B4 states [`Shipped i`](../../verification/phase3/P3FinalShipped.lean)
for one fixed external installation. The [B5 audit](../../verification/phase3/claim-audit.md)
is complete. B6–B8 addressed specific definition and compiler gaps.
The B9 roadmap above supersedes the original handoff criteria.
Use the current B9.4c inventory for open obligations. The earlier Step 1
below is the completed abstract specification milestone, A.

## Step 1 — source interpretation

**Step A — minimal compositional specification in Lean.** Start
from abstract Thor constructs, lexical context, language settings and the
specified behavior of inherited Odin operations. Give a common judgment
for their meaning. For each construct, define which inputs its children
and context supply, what it requires, what it does and what it returns
or rejects. Pass effects and exits through the enclosing rule. Reuse
shared rules instead of enumerating combinations.

A relation is sufficient. For instance, assignment can order destination
capture, evaluation and writes by relating successive states. There is no
requirement to compute those states in an executable interpreter. A
missing definition cannot stand for rejection or divergence. A free
parameter supplying the expected Thor outcome or choosing an arbitrary
rule for the construct leaves a gap.

Use the [specification tracker](../../verification/phase3/source-progress.md)
and [restart notes](translation-progress.md#current-checkpoint).
Typecheck changed definitions and use small distinguishing cases for
disputed meanings. Finish when the local rules and their composition
determine the permitted program behavior without an unspecified Thor
decision. Check that condition by reviewing the shared judgment.

Defer interpreting raw text, replaying commands, expanding the reference
evaluator, changing the compiler and proving implementation correspondence.
Later work must relate actual Thor input and emitted Odin to the rules.
That connection can use relations throughout. A full Lean interpreter
is optional. The earlier reviews below provide definitions and historical
evidence. Their executable checks are outside this milestone.

## Reviewed stages 1–4 of the definitions-first plan

Start with the meaning of a Thor program, independent of what the current
compiler accepts or emits. Use the existing examples to test those rules.
Do not add an interpreter for a particular example to increase a count.
The priority commands are ordinary `thor build`, `thor run` and `thor vet`.
Keep the required standalone Odin behavior and all recorded disagreements
visible. Work locally and leave the Windows PC offline.

| Stage | Work | Evidence needed to close the stage |
| --- | --- | --- |
| 1. Shared foundations | Define types and conversions, values, lexical scope and binding identity, places versus stored values, permissions, lifetime, effects and outcomes. Reuse the existing storage and observation model. | Each category has a precise representation and invariants. Reading a place, writing it and taking a view refer to the same storage. Failed evaluation, rejection, divergence and a missing rule stay distinct. |
| 2. Recursive rules | Build expressions, statements, calls, declarations and projects from their immediate parts. Specify operand order, branch selection, control transfer, defer and cleanup. | Each form accepts arbitrary admissible subterms through the same interface. Representative composition proofs cover nesting and effects. Limits of an executable reader cannot define legal syntax. |
| 3. Thor extensions and inherited behavior | Define each extension as a rule on those same objects. Identify the exact behavior inherited from Odin, including where Thor deliberately departs from it. | Each rule specifies side conditions, errors and interaction with the shared state. No invocation of Thor decides what the source is supposed to mean. |
| 4. Coverage and interactions | Audit the grammar, rule inventory and overlap with the existing independent readers. Test the definitions with examples, negative cases and deliberately changed outcomes. | Every source form and interaction has a rule or an explicit, justified exclusion in the agreed domain. A valid input left to an unspecified interpreter keeps the stage open. Demonstrate the connection to the ordinary command obligations. |

### Stage 4 completion criteria

**Scope for the rest of stage 4.** Write the smallest precise rule that
can be used by all enclosing forms. For each family, check what its
subterms produce, what state it changes, which effects and failures it
propagates, and which assumptions the next rule needs. If those match,
use the existing composition rule. Add a separate interaction rule only
when a construct changes how another is interpreted, such as a defer
observing the current value of a named result during return. Check a
representative composition and a counterexample when they help distinguish
the intended meaning. Stop there when the definition is clear. Leave
exhaustive execution, independent reader expansion, and proofs about the
shipped compiler for later. An unspecified premise is still a gap.

A Lean definition may be a mathematical relation. A complete executable
interpreter is optional. Check each rule and interaction in this order.

1. **Meaning.** State how the source form determines the types, values,
   places, effects and outcomes of the program. Specify the conditions for
   rejection and all allowed choices. Name the exact inherited Odin
   operation and its inputs where delegation is appropriate.
2. **Composition.** Derive the inputs of that rule from its surrounding
   scope and subterms. Follow the same bindings, heap and control effects
   through a call, a branch and cleanup. An abstract operation with no
   specified meaning, or an assumption of the result to be derived,
   keeps the affected obligation open.
3. **Evidence.** Check representative proofs in Lean, negative controls,
   and examples under ordinary build, run and vet. Record the coverage
   of executable readers independently. When one stops, determine whether
   the underlying definition is missing, the connection between rules is
   missing, or only the executable implementation is missing.

Require coverage of the entire agreed source domain. The existing list
of examples is a test set. Neither a complete replay of that list nor
proof of correspondence to the production compiler is required here.
Preserve discrepancies for the later correspondence work.

Stages 1–3 passed focused checks at the resolved-rule boundary. The
[stage 4 audit](../../verification/phase3/definition-review.md) covers
all 94 registry entries and 332 contexts. Use [family questions](../../verification/phase3/semantic-review.md)
and the `semantic_review` index for the definition and composition work.
Use the [typed collection relation](../../verification/phase3/README.md#typed-collection-rules)
as an example of a rule that extends beyond the executable reader.
The `surface_links` index in
`python3 -m verification.phase3.definition_audit --json` records direct
citations of the general reader, separately from open obligations.
The language rows have 74 direct citations out of 83 when counted
once per row. The two command policies and nine implementation rows
are reported separately. The `interaction_review` index preserves the
whole set of language rules in each of 136 multi-rule contexts and
identifies three that lack a direct citation for one or more rules.
There are 14 with a common citation and 119 with separate citations.
None of these figures measures full coverage.

### Resolved rules and evidence

The minimal definition review through stage 4 is complete at the
resolved-rule boundary. The audit uses the normative text, Lean
relations and the named operations of the pinned Odin revision.
Its [final checkpoint](translation-progress.md#current-checkpoint)
records the tests and the limits of this conclusion. Independent
instantiation from arbitrary source and agreement with the shipped
compiler remain open.

For the definition of a composition, use the [rules at resolved
occurrences](../../verification/phase3/README.md#definitions-first-extensions)
and the [family review](../../verification/phase3/semantic-review.md#composition-at-the-resolved-boundary).
Fix the constructor, lexical binding, signature, operand packs, effect
order and authority at that occurrence before using its local equation.
The formal substitution result is conditional on this choice. Checking
that every raw source input admits the right instantiation remains
separate. An executable reader that declines a case does not disallow
the program. The following notes describe the witnesses, including
limitations of earlier readers.

[The source path](../../verification/phase3/P3GeneralSurface.lean)
now instantiates the fixed scalar rules for a restricted class of
programs, including untyped constant arithmetic, context-dependent
conversion, typed scalar call signatures at three floating widths,
fixed arrays, shared integer views, named plain records, text, local
constants, multiple or named results and iteration over arrays, slices
and integer ranges. [Switches](../../verification/phase3/P3GeneralBranchCases.lean)
compose with loops, calls, parallel stores and results. The [array rules](../../verification/phase3/P3GeneralFixedCases.lean)
cover both value and address passing in the default Odin convention.
[Argument placement](../../verification/phase3/P3GeneralRoutes.lean)
covers omitted and reordered values. [Call syntax](../../verification/phase3/P3GeneralFoldSyntax.lean)
separates original spellings from expanded values and specialization keys.
[The same routing rule](../../verification/phase3/P3GeneralFoldRoute.lean)
supplies callback and staged arguments, including metadata. The original
canonical operand spellings, inferred types and substitutions are inputs
to this rule. [Formatting](../../verification/phase3/P3GeneralDisplayCases.lean)
checks field order, temporary cleanup and reads through aliases.
[Formatting helpers](../../verification/phase3/P3GeneralFormatProofs.lean)
keep named arguments in written order and give the result separate
ownership. [Destination rules](../../verification/phase3/P3GeneralFormatDelivery.lean)
preserve the chosen allocator, effect order, actual byte count and
ownership through a partial write or an owned copy. Explicit allocator
arguments remain outside the scalar example reader.
[Optional Boolean results](../../verification/phase3/P3GeneralFallbackCases.lean)
compose with discarded assignments, early returns and cleanup.
[Sequence and interval tests](../../verification/phase3/P3GeneralSearchCases.lean)
cover scalar equality, ordered bounds and integer powers.
[Value specialization](../../verification/phase3/P3GeneralSpecialization.lean)
keeps typed constant identities across calls and separates runtime
branch checking from static selection. [Filtered visits](../../verification/phase3/P3GeneralRows.lean)
carry effects and storage from one element to the next. [Keyed results](../../verification/phase3/P3GeneralKeyCases.lean)
keep the last integer payload for a repeated key. [Package constants](../../verification/phase3/P3GeneralGlobals.lean)
share resolution across files, with an explicit bound for both resolved
and unresolved work lists. [File scope](../../verification/phase3/P3GeneralImportScope.lean)
combines explicit SDK imports, local shadowing and qualified lookup
through the shared export rules. [Package calls](../../verification/phase3/P3GeneralHostScalar.lean)
use the same resolved control machine for a closed scalar subset.
[Runtime barriers](../../verification/phase3/P3GeneralRetention.lean)
and [typed declarations](../../verification/phase3/P3GeneralDimensionCases.lean)
connect this boundary to evaluation order and constant array extents.
[Generic instances](../../verification/phase3/P3GeneralGeneric.lean) and
[callable cells](../../verification/phase3/P3GeneralTargets.lean) now
support selected scalar signatures across host and runtime calls.
[Type and value arguments](../../verification/phase3/P3GeneralTypeProofs.lean)
have distinct roles and a shared specialization key. Removing their
compile-time positions preserves the order of runtime expressions.
[Examples](../../verification/phase3/P3GeneralTypeCases.lean) combine
explicit and inferred types, callbacks, generic constant defaults,
compile-time branches, records, slices and named values.
[Lexical groups](../../verification/phase3/P3GeneralEnclosure.lean)
now bind local procedures at the top of each procedure body. Inner
and outer substitutions are separately recoverable, and the
[scope proofs](../../verification/phase3/P3GeneralLexicalProofs.lean)
exclude runtime operands from the inherited environment. [Cases](../../verification/phase3/P3GeneralLexicalCases.lean)
exercise nested specializations, direct and indirect calls, recursion,
host evaluation and explicit conversions. A nested `fn` reading an
outer integer parameter known at compile time remains a recorded
[compiler disagreement](../../verification/phase3/P3GeneralLexicalLimits.lean).
[Declared scalar identities](../../verification/phase3/P3GeneralScalars.lean)
now follow aliases, file-scoped imports, explicit conversions, typed
storage and specializations. The [proofs](../../verification/phase3/P3GeneralNominalProofs.lean)
and [controls](../../verification/phase3/P3GeneralNominalLimits.lean)
distinguish shared layout from assignment compatibility and checked
constant ranges from runtime wrapping. The time conversion uses the
SDK's separate rounding of signed seconds and remaining nanoseconds.
[Enum layout](../../verification/phase3/P3GeneralEnumLayout.lean)
has a partial constructor for members that all fit their base.
[The inherited rule](../../verification/phase3/P3GeneralEnumCode.lean)
separates exact constants from the integer obtained on storage.
Formatting uses the first name with the observed value. The proof starts at resolved
initializers. [Source selection](../../verification/phase3/P3GeneralEnumCases.lean)
now covers earlier members, contextual names and switch coverage by code.
[Mixed record fields](../../verification/phase3/P3GeneralMixedFields.lean)
preserve the declared type across storage. [Promoted fields](../../verification/phase3/P3GeneralUsing.lean)
use native member identities at the actual specialization. Resolve each
access through the current receiver. The [example reader](../../verification/phase3/P3GeneralUsingCases.lean)
handles selected record pointers. [Mixed operations](../../verification/phase3/P3GeneralWiring.lean)
match the ordered tree of resolved occurrences, operand roles and
result packs. One static form supplies every activation of an instance.
Deriving the forms from raw syntax and supplying faithful native
operation meanings are distinct from the composition result.
[Source policies](../../verification/phase3/P3GeneralFileRules.lean)
are checked against the original file selection, including occurrences
in untaken arms. The source range must fit the file and a generic call
cannot impose its caller's dialect on the body.
For [installed declarations](../../verification/phase3/P3GeneralServiceCall.lean)
prefer the retained body over a primitive summary. [Zipped column
views](../../verification/phase3/P3GeneralZip.lean) preserve access paths
and borrow permissions through named or positional binding. Keep the
[native discrepancy](../../verification/phase3/README.md#reordered-columns)
separate from the rule.
[Grouped constants](../../verification/phase3/P3GeneralConstantGroups.lean)
separate selection from sibling resolution. [Group proofs](../../verification/phase3/P3GeneralGroupProofs.lean)
preserve binders and initializer order. [Tests](../../verification/phase3/P3GeneralGroupCases.lean)
observe address effects even when a static switch skips its stores.
[Nonreturning arms](../../verification/phase3/P3GeneralDecisions.lean)
include unshadowed builtin traps. A user procedure with the same name
still requires ordinary result checking.
[Library lookups](../../verification/phase3/P3GeneralImportScope.lean)
now check actual collection roots. [Slice services](../../verification/phase3/P3GeneralSequence.lean)
read and write the same modeled storage as their callers.
[Dependent constants](../../verification/phase3/P3GeneralConstExprCases.lean)
use expression dependencies across files, discharge package assertions
and materialize fixed integer arrays after filtering.
[File selection](../../verification/phase3/P3GeneralSourceFiles.lean)
now separates directory suffixes, build tags and active declarations.
The [agreement proof](../../verification/phase3/P3GeneralFileAgreement.lean)
preserves the original file and package offset on the shared domain.
[Embedded headers](../../verification/phase3/P3GeneralFieldCases.lean)
separate the copied record from the original backing through ordered
stores and track protected targets by field through replacement.
[Procedure views](../../verification/phase3/P3GeneralViewCases.lean)
propagate inferred access through ordinary calls and distinguish
the permissions of individual returned slices.
[Overlapping copies](../../verification/phase3/P3GeneralCopyProofs.lean)
read before writing, including through aliases. Checked function inputs
remain protected regardless of the caller's access. The
[reader comparison](../../verification/phase3/surface_audit.py) checks the overlap
on flat fixture packages and reports the first unresolved judgment
for bundled examples that fit a single-directory request. For signature
and body stops it also reports which sibling declarations cannot be read
in the original environment. Original byte ranges and statement prefix
hints help locate missing rules without changing any result. Count source readings and finite observations
separately. The [replay checks](../../verification/phase3/P3GeneralReplayChecks.lean)
exclude missing-package and query rejections from successful replay.
[Installed runtime imports](../../verification/phase3/P3PackageSyntax.lean)
distinguish shipped packages from project collection overrides. The
[exact arithmetic cases](../../verification/phase3/P3GeneralBigCases.lean)
combine typed operators, generic calls, text and owner lifetimes.
[Host results](../../verification/phase3/P3GeneralLocalHost.lean) now
carry canonical exact digits and no host address through local `#run`
and package constants. [Local and nested records](../../verification/phase3/P3GeneralEmbeddedCases.lean)
distinguish shallow header copies from owned numeric copies.
[Record string fields](../../verification/phase3/P3GeneralTextHeaderCases.lean)
compose with nested layouts, mutable assignments and ordinary calls.
[The storage proof](../../verification/phase3/P3GeneralWriteProofs.lean)
preserves all bytes and intact references through a fitting write and read.
[Single record results](../../verification/phase3/P3GeneralAggregateDelivery.lean)
can transfer fresh strings and integer slices through nested fields.
[Result promotion](../../verification/phase3/P3GeneralPromotion.lean)
distinguishes repeated pure result storage from ordinary shallow copies.
The rule covers lexical retirement only. A cleanup that changes a result
before delivery still needs a separate derivation.
[Exact field conversion](../../verification/phase3/P3GeneralNumericFields.lean)
and [command checks](../../verification/phase3/P3GeneralNumberCases.lean)
connect extended formatting, wide native values and width errors to
the same source path. [Integer slice literals](../../verification/phase3/P3GeneralLiteralCases.lean)
separate backing lifetime, read-only access and cleanup across calls
and early exits. [Computed slice lengths](../../verification/phase3/P3GeneralCopyProofs.lean)
use a single evaluated operand, account for nil and checked traps, and
leave oversized requests outside the successful allocation profile.
[Returned slices](../../verification/phase3/P3GeneralDelivery.lean)
can pass through several calls, including recursive ones. The
[closure theorem](../../verification/phase3/P3GeneralDeliveryProofs.lean)
checks a finite set of candidate results against every retained return.
[Scoped consumers](../../verification/phase3/P3GeneralDeliveryCases.lean)
preserve the original release ticket and evaluate mixed result lists
before registering cleanup. [Failure traces](../../verification/phase3/P3GeneralDeliveryLimits.lean)
locate invalid accesses separately from unsupported programs.
[Dynamic integer arrays](../../verification/phase3/P3GeneralGrow.lean)
share storage across header and slice copies. The
[growth proofs](../../verification/phase3/P3GeneralGrowProofs.lean)
distinguish in-place writes from generation changes. The
[argument tests](../../verification/phase3/P3GeneralGrowCases.lean)
exercise the difference between passing a location and computing a
value, including the unchanged `scoped_owners` source.
[Procedure effects](../../verification/phase3/P3GeneralHelpers.lean)
now admit helpers with confined writes. The
[proof from the reader](../../verification/phase3/P3GeneralHelperProofs.lean)
uses unique declaration identity and a closed set of retained edges.
[Source cases](../../verification/phase3/P3GeneralHelperCases.lean)
exercise borrowed addresses, writable iteration, temporary slice
arguments and the order of reads from compound destinations.
[Finite floating operations](../../verification/phase3/P3GeneralFloatOps.lean)
now connect host evaluation, ordinary expression typing and the
installed square-root service. The
[proofs](../../verification/phase3/P3GeneralFloatProofs.lean) characterize
nearest-even selection on the scaled lattice and recovery of a typed
host result. [Source tests](../../verification/phase3/P3GeneralFloatCases.lean)
cover the interaction of fixed-array equality with intervening writes
and argument passing, including the unmodified `pure_calls` program.
[Ordered reductions](../../verification/phase3/P3GeneralExtrema.lean)
compose array snapshots, the final borrowed slice, typed seeds, optional
results, type queries and host calls. The [general integer proof](../../verification/phase3/P3GeneralExtremaProofs.lean)
establishes membership and the extremal bound on nonempty inputs.
[Command tests](../../verification/phase3/P3GeneralExtremaCases.lean)
include the unmodified `extrema` program.
[Owned text results](../../verification/phase3/P3GeneralLabelCases.lean)
connect retained branches, ownership transfer, staged evaluation and
caller cleanup. The two source readers agree on the empty literal
and neither yields a successful replay for the borrowed nonempty result.
[SDK composition](../../verification/phase3/P3GeneralSortCases.lean)
connects file-local imports to signed sorted copies and optional
integer conversion, including argument order and error prefixes.
[Allocation policy](../../verification/phase3/P3GeneralAllocation.lean)
checks the retained call graph for active file and procedure restrictions.
[Proofs](../../verification/phase3/P3GeneralAllocationProofs.lean)
connect the graph decision in both directions to allocation and unknown
effects. Distinct frame retirement preserves outstanding owner cleanup.
[Tests](../../verification/phase3/P3GeneralAllocationCases.lean) include
the unchanged `no_alloc` program and the difference between runtime
materialization of a host string and a static constant. The
[negative cases](../../verification/phase3/P3GeneralAllocationLimits.lean)
separate malformed attributes from computed policy stops.
[Positive cases](../../verification/phase3/P3GeneralAggregateDeliveryCases.lean)
and [negative controls](../../verification/phase3/P3GeneralAggregateDeliveryLimits.lean)
exercise shared and independently owned record fields.
[Result packs](../../verification/phase3/P3GeneralHeaderCases.lean)
now include addressable string headers, mixed switch arms and cleanup
through discarded positions. [Access reports](../../verification/phase3/P3GeneralTraceLocation.lean)
connect the failing operation and its history to the effective input
bytes, including edited buffers. They cover one class of source
diagnostic. [Annotations](../../verification/phase3/P3GeneralNotices.lean)
are checked on selected declarations. A resolved use of a binding
marked unused remains mandatory even if its vet advice is muted.
[Scope checks](../../verification/phase3/P3GeneralNoticeProofs.lean)
distinguish legal shadowing from a repeated declaration.
[Result queries](../../verification/phase3/P3GeneralQueries.lean)
recheck selected signatures against the final package table, preserving
the dependencies of an unevaluated call. The [composition checks](../../verification/phase3/P3GeneralQueryComposition.lean)
include generic callback instances, ownership of forwarded strings
and a value constraint used in a runtime collection. This reader only
handles some predicates, dependent defaults and overloaded targets.
For the general rule use the [ordered clauses](../../verification/phase3/P3GeneralWhere.lean)
of each candidate, its own resolved bindings and the selected interface
even for an unevaluated result query.
[Range binders](../../verification/phase3/P3GeneralRangeScopes.lean)
inherit the enclosing bindings for their endpoints. [Per-file indexing](../../verification/phase3/P3GeneralBoundsMode.lean)
uses the bounds mode of the file containing each expression. A separate
reversed-slice control agrees on the trap site and disagrees on live
storage. General storage correspondence, generated-source mapping and
diagnostic selection remain open. [Procedure contracts](../../verification/phase3/P3GeneralContractProgram.lean)
now apply to flat integer slices in the general reader, including
forwarding, read-only specializations and conditional transfers.
[Negative controls](../../verification/phase3/P3GeneralContractLimits.lean)
separate missing summaries from failed effect checks. The restricted
destination cases are covered below. General destination ownership,
worker and shared contracts still need source connections.
[Nested slices](../../verification/phase3/P3GeneralNested.lean) use
the shared generation and lifetime rules at every rank. The [header
proof](../../verification/phase3/P3GeneralNestedProofs.lean) preserves
the original reference, size and valid release ticket under a mutable
round trip and strips authority on a protected load. The
[source rules](../../verification/phase3/P3GeneralNestedSurface.lean)
cover integer row literals, reads, overwrites and iteration. The
remaining row contract and dynamic container cases stay open.
[Spread](../../verification/phase3/P3GeneralSpread.lean) now composes
with filtering and both runtime and constant integer collections.
[Local declarations](../../verification/phase3/P3GeneralBlockVisibility.lean)
include forward references and nested shadowing. [The controls](../../verification/phase3/P3GeneralSpreadLimits.lean)
retain the disagreement on a slice cut directly from the loop binder.
[Row cleanup](../../verification/phase3/P3GeneralRowOwners.lean)
now connects the owned integer row headers to a checked drain exit.
[Source contracts](../../verification/phase3/P3GeneralRowBoundary.lean)
now check callers and all helper paths for direct owned integer row
traversals. The remaining gaps include arbitrary dynamic destinations,
mixed contracts beyond direct slice calls and a general relation between
runtime loops and these paths.
[Transfers](../../verification/phase3/P3GeneralRowPlace.lean) now connect
a checked helper exit to the two-word header and new release authority.
[Destination binding](../../verification/phase3/P3GeneralRowDelivery.lean)
uses the formal parameter identity and updates the actual heap slot.
[Written arguments](../../verification/phase3/P3GeneralRowBindingCall.lean)
now determine that binding for a direct typed integer slice slot.
[Both exits](../../verification/phase3/P3GeneralRowBindingCommit.lean) have
a constructive heap result for the prepared transfer. [Growing lists](../../verification/phase3/README.md#transferring-a-row-into-a-growing-list)
now cover reservation, allocator refusal, relocation and ownership of
each live header. An append cannot fail with spare capacity. The
[checked exit](../../verification/phase3/P3GeneralRowRetry.lean)
uses actual storage transitions for one demand. The [activation rule](../../verification/phase3/P3GeneralActivation.lean)
now composes simultaneous demands on one reached history. [Control frames](../../verification/phase3/P3GeneralCallScope.lean)
identify entry and exit through recursion and deferred cleanup. The [list binding](../../verification/phase3/P3GeneralListBinding.lean)
selects a writable inline descriptor from the argument frame and links
its contents before and after growth. The [source fixture](../../verification/phase3/P3GeneralListExitCases.lean)
exercises success and refusal. The [contract connection](../../verification/phase3/P3GeneralListPaths.lean)
derives the general two-argument `.take` obligation given the original
physical paths and transfer history.
[The source history](../../verification/phase3/P3GeneralRowEndToEnd.lean)
now derives access labels and named obligations from the selected
closed caller program. [The callee connection](../../verification/phase3/P3GeneralRowDelivered.lean)
matches a source call and actual parameters to the indexed store.
[Growth](../../verification/phase3/P3GeneralRowAllocated.lean) preserves
each live row while retiring the old backing. [Settlement](../../verification/phase3/P3GeneralOwnerSettlement.lean)
follows a name through each later generation to its release or actual
return. [Typed locations](../../verification/phase3/P3GeneralLocalHeader.lean)
connect a checked slice declaration to its own header slot. [The access proof](../../verification/phase3/P3GeneralPlaceTraffic.lean)
shows why the slot must be carried before instruction erasure.
[Source paths through calls](../../verification/phase3/README.md#source-paths-across-procedure-calls)
now derive the typed frames, history and cleanup of normal closed runs
in the flat integer slice fragment from elaborated source. Full-length
views retain their source ticket without gaining release rights.
[Read-only arguments](../../verification/phase3/P3GeneralTraceQualifier.lean)
now carry a view of the actual storage into a `.read` call even when
the formal has `#ro`. [Effective permissions](../../verification/phase3/P3GeneralTracePermissions.lean)
restrict a writable borrow on a protected formal to a read.
[Coverage](../../verification/phase3/P3GeneralTraceCoverage.lean) follows
every call position. [The flat contract checks](../../verification/phase3/README.md#contracts-on-actual-calls)
derive each reached contract's obligations and disposition of returned
owners from the recorded inputs, effects, results and continuation.
[Crossing a header](../../verification/phase3/P3GeneralCrossBacking.lean)
uses a separate receipt. [Stored row paths](../../verification/phase3/P3GeneralTraceRowSource.lean)
now recover that receipt from the actual indexed store and preserve
the row and path through relocation in the closed list profile.
[Mixed calls](../../verification/phase3/README.md#mixed-ownership-in-one-execution)
now use the same heap for row operations and ordinary integer slice
procedures. The proof covers read and write borrows across growth and
examples with two receiver updates. [Dynamic calls in those executions](../../verification/phase3/P3GeneralMixedJoinedSource.lean)
now connect the source body, exact activation and continuation to the
contract and caller obligations. [Actual arguments](../../verification/phase3/P3GeneralMixedSourceArguments.lean)
now follow the selected formal's demand from the source token to the
entry value. [Returned slices](../../verification/phase3/P3GeneralMixedPublication.lean)
include owned results and views of multiple possible input slices.
[Guarded returns](../../verification/phase3/P3GeneralMixedGuardReturn.lean)
resume the caller using the actual Boolean while preserving earlier
effects. [Examples](../../verification/phase3/P3GeneralMixedChoiceCases.lean)
combine this rule with distinct calls and allocation outcomes.
[Products](../../verification/phase3/README.md#named-results-and-inline-records)
use multiple results and nested paths in ordinary calls.
[Named returns](../../verification/phase3/P3GeneralProductResultPlaces.lean)
open fresh cells at the actual call. Support includes bare returns,
assignments to nested fields, simultaneous header swaps and cleanup
before handing off a saved result. Remaining work includes combining
those calls with row operations, general argument expressions,
unbacked slice results and arbitrary overlapping updates. [Callback dispatch](../../verification/phase3/P3GeneralDispatch.lean)
connects the chosen instance to the effect graph given ranked candidates
and resolved edges. [Type and integer constraints](../../verification/phase3/P3GeneralConditions.lean)
filter substituted candidates before ranking. [Host selection](../../verification/phase3/P3GeneralCallPolicy.lean)
uses the winner's own key and effects. Initial substitutions, ranks
and graph completeness remain open.
[Staged publication](../../verification/phase3/P3GeneralPublication.lean)
requires a delivered ownership tree before graph reconstruction.
[Materialization](../../verification/phase3/P3GeneralMaterialize.lean)
derives the logical image and fresh destinations for a checked
single result under successful allocation.
[Command agreement](../../verification/phase3/P3GeneralCommandLink.lean)
connects successful, rejected and divergent schedules of resolved jobs to
the same evaluation and vet machine. [Resolved jobs](../../verification/phase3/P3GeneralFoldCall.lean)
now take the ordinary body, supplied operands, specialization, storage
layout and host configuration from the same call. [Delivery](../../verification/phase3/P3GeneralFoldResult.lean)
uses the host's returned graph and distinguishes the value visible to a
parent expression from the runtime copy. [Operand placement](../../verification/phase3/P3GeneralFoldRoute.lean)
is shared with ordinary calls. [Reachable attempts](../../verification/phase3/P3GeneralFoldEffects.lean)
supply a lower bound on effects for each invocation.
[Dependencies](../../verification/phase3/P3GeneralFoldFootprint.lean)
combine all retained children of a resolved body with its admissible
entry traces. Follow calls by specialization key. [Input formation](../../verification/phase3/P3GeneralEntry.lean)
ranges over all converted operands with legal permissions, backing and
caller obligations. It uses the [same callback rule](../../verification/phase3/P3GeneralParameterUse.lean)
as an ordinary call. At the [source continuation](../../verification/phase3/P3GeneralContinuation.lean)
retain the logical result graph without the helper's authority.
[Use the enclosing expression](../../verification/phase3/P3GeneralPlacement.lean)
to choose whether to request a result, consume it inside the host,
publish a constant or materialize a runtime value. The same rule
composes through any number of guards and unevaluated operands.
[Primitive selection](../../verification/phase3/P3GeneralFoldOrigin.lean)
retains the file and binding of the original reference through aliases.
[Selectors and labels](../../verification/phase3/P3GeneralGuards.lean)
use the required call rule in source order and resume with only
the chosen body. A later condition cannot replace an earlier
diagnostic or execute after a match.
[Package scope](../../verification/phase3/P3GeneralCatalog.lean)
and [value prerequisites](../../verification/phase3/P3GeneralPrerequisites.lean)
now share the same guard answers. A legal order must resolve each
reached reference to the same original declaration as the finished
package. [Compose the answers](../../verification/phase3/P3GeneralAgenda.lean)
using the existing job continuations. Requiring a constant result
introduces a value dependency. Calling a recursive procedure by its
header does not. Record the [sibling shadowing discrepancy](../../verification/phase3/README.md#open-compiler-bug--selected-alias-hidden-by-a-sibling)
for compiler correspondence.
For [variadic calls](../../verification/phase3/P3GeneralVariadic.lean),
derive the rest of the argument list at each candidate's own boundary.
Keep the written operands for overload scoring and reflection, then
route one slice to the declared rest parameter. The native boundary
supplies conversions, backing and lifetime for the packed slice.
The public [layout rule](../../verification/phase3/P3GeneralFoldLayout.lean)
counts nesting along type paths, including recursive references.
Keep the [fixed-capacity result discrepancy](../../verification/phase3/README.md#open-compiler-bug--fixed-capacity-result)
for the later comparison with production.
Take the [original attachment](../../verification/phase3/P3GeneralFoldFootprint.lean)
from the active source declaration once. All specializations retain its
clauses in order, even when the callable is unused or passed indirectly.
Use the [specialized header](../../verification/phase3/P3GeneralContractPorts.lean)
to derive component names and shapes for a retained ownership annotation.
Resolve arguments and results with the same nominal layouts used for
inference. An operand's inventory distinguishes sibling field paths.
Use [candidate-local values](../../verification/phase3/P3GeneralFoldRanks.lean)
and distances from the same inherited conversion. Preserve written
positions through variadic expansion and supplied names. Use the
[shared checks](../../verification/phase3/P3GeneralChecking.lean)
to distinguish independent errors, prerequisites and inactive branches
before handing off the outcome to the ordinary command duties.
[Local scope](../../verification/phase3/P3GeneralNameRules.lean) combines
the active declaration groups with the original file scope. Reuse that
scope at the alias initializer and the declaration's slot at the use.
Use [separate local cursors](../../verification/phase3/P3GeneralLocalWhen.lean)
during native conditional declaration collection and statement checking.
Require the source rule on the complete input and output packs at each
node before erasing permissions for the operational signature.
Use [the original attribute members](../../verification/phase3/P3GeneralFoldFootprint.lean)
and [argument-relative permissions](../../verification/phase3/P3GeneralAdmission.lean).
Keep caller storage paths for lifetime checks. Take the [target](../../verification/phase3/P3GeneralPlacement.lean)
and layout from one installed Odin configuration. Keep the
[vet label mismatch](../../verification/phase3/README.md#target-spelling-disagreement)
for the production review. Derive the [embedded slices and callbacks](../../verification/phase3/P3GeneralAdmission.lean)
from finite paths through the typed operand. Target field identities,
tags, available lengths and individual native storage edges remain
inputs to that rule. [Project command inputs](../../verification/phase3/P3GeneralRequestKey.lean)
before selecting the program. The [staged request](../../verification/phase3/P3GeneralRequestPlan.lean)
preserves the selected entry and table. Check the
[local equation](../../verification/phase3/P3GeneralSourceEquations.lean)
on terms in their original operand groups, including skipped children.
Use the [child position](../../verification/phase3/P3GeneralMixedRule.lean)
within the resolved entry or body to distinguish implicit operations at
the same span. At an inline name, [select the active location](../../verification/phase3/P3GeneralPlaceUse.lean)
under its declaration's substitution. Check its lifetime at the actual
load or store. At a defer, check return permission
before merging branches. See the [family review](../../verification/phase3/semantic-review.md#composition-at-the-resolved-boundary).
The substitution theorem assumes an independently specified equation.
For a normal `fn` return, [compare the caller before and after](../../verification/phase3/P3GeneralFunctions.lean).
Require all new live cells and tickets to be reachable from the results.
The [unrelated allocation example](../../verification/phase3/P3GeneralReturnFrameCases.lean)
would pass a weaker check of result paths and preexisting objects alone.
At a named call, [resolve the whole group](../../verification/phase3/P3GeneralNameRules.lean)
and check [every member](../../verification/phase3/P3GeneralCandidates.lean)
at the same written occurrence. Use the selected instance when
supplying defaults and entering the body. The pinned Odin rules still
supply native applicability and conversion facts. Applying those rules
to source bytes in the shipped compiler belongs to correspondence.
Preserve the [type query mismatch](../../verification/phase3/README.md#open-compiler-bug--execution-inside-a-type-query)
for production correspondence.
All 1,263 positive fixtures yield a finite observation in at least
one reader. The 26 with earlier evidence alone now have an
independent report of the general reader's first missing rule. Fifteen flat bundled programs have matching output
and 13 remain open.
[Standalone Odin](../../verification/phase3/README.md#open-compiler-bug--checked-calls-into-the-sdk)
still fails on checked calls into the private SDK mirror for both
`core:math` and `core:time`.
A repeated conversion in a checked function still exposes a disagreement
between the reference and the compiler.
Two further configurations remain separate. A [negative proof](../../verification/phase3/P3GeneralPending.lean)
shows that neither order of two executable readers covers the bundled
comprehensions program. It makes no claim about the general typed rules. Keep
the full domain, including these cases, in the [progress file](translation-progress.md).
The 189 baseline obligations and seven joint proof questions track
additional work. Their counts do not measure how many language rules
have a complete source interpretation.

The stages are ordered by dependency. A focused test can exercise several
layers before a whole stage closes. Keep those partial results separate
from completion. Count a previous proof only within its stated domain.
A missing definition cannot be replaced by a proof hole.

**After stage 4** reassess the production correspondence statement and
implementation definitions, then plan the remaining proofs separately.
The older phase numbers and worksheets below record work that can be
reused. They do not expand this active goal.

### Command distinction

Valid generation must deliver Odin that stands alone. If Odin rejects the
exact file and Thor repairs it later during a checked command, that is a
failure of the generation claim. Require the printed entry path and
the exit-time files under the original target settings. Include all
Odin children of the returned package. Allow the required project and
runtime collection mappings and preserve user-specified bindings. Add
no behavioral options. A staged buffer or later retry
cannot serve as evidence. Track the
[unused-local counterexample](../../verification/phase3/README.md#open-compiler-bug--valid-unused-local)
[collection directory spelling](../../verification/phase3/README.md#open-compiler-bug--collection-directory-spelling)
and [unrelated immutable binding](../../verification/phase3/README.md#open-compiler-bug--unrelated-immutable-binding)
as compiler bugs. For invalid input only, a generation request may emit
unusable intermediate text. Require the corresponding checked command
to reject at the original cause. Preserve native diagnostic policy when
explicitly selected. No extra verification switch changes this domain.

## Phase 3 — definitions and proof structure

Build separately from the pinned Phase 2 inputs and from the release graph.
Keep the statements of the 47 bridges, the four joins, the reviewed routes
and the original register. Replace the four reserved definitions with
definitions, never proof holes. Only propositions may have outstanding
proofs. Give each outstanding theorem an identifier, dependencies and
a checkable type. Prove representative results during construction.
If a representation loses information, repair the design before freezing
the handoff. Keep unsupported cases visible.

| Stage | Required definitions and connections | Representative check |
| --- | --- | --- |
| 3.1 | Independent meaning of raw Thor, delivered Odin, valid and invalid requests, effects, termination, ABI, storage, diagnostics and external choices | Determinacy, rejection and divergent traces |
| 3.2 | Source-bound execution of the shipped compiler, including frontend, fallback and fast paths. Pilot through scalar declarations and an invalid write | Source change, selected call and delivered bytes |
| 3.3 | Invariants and descent for all five passes, adaptive reads, exact meaning of a register obligation | A transition decreases, unrelated evidence cannot substitute |
| 3.4 | Physical reads, overlays, listing, settings, toolchain and snapshot | Selection changes with a relevant read |
| 3.5 | Headers, tokens, literals, expressions, statements, packets, active scopes, lookup, specialization, mandatory checks | Original offsets and selected declaration |
| 3.6 | Dispatch, operands, places, control, calls, ownership, host evaluation and arbitrary nesting | Ordered effects, aliasing and cleanup |
| 3.7 | Print, helpers, libraries, storage, workers, finish and independent target interpretation | Recovered behavior, observable lifetime |
| 3.8 | Files, launch, retries and warm versus isolated execution | Changed reply, interruption, launch settings |
| 3.9 | Source, target, scope, actual run, diagnostic report, positive and negative witnesses | Exact composition into Universal published |
| 3.10 | Register, seven cross-feature combinations, premise and dependency audit, release refusal | Removal, stale input, altered goal, hidden admission |

The execution order is load → inspect → lower → emit → send. Prove
availability and refusal at each transition and transport those results
through cache reuse. Revisit the [B13 gaps](translation-post.md) across
passes. A supported fragment, example or successful comparison never
determines the domain. Require a noncircular connection to production
for every pass. Record all trusted boundaries explicitly.

**Exit check.** Inspect the definitions, quantify over the whole intended
domain, check representative proofs without admissions, and trace all
outstanding proof statements into the roots. No missing semantics, choice
of implementation or new definitions may be left to the proof author.
A clean skeleton build alone cannot certify this.

### General definitions and reuse

Keep the three statements of work separate.

1. Define the source semantics for all admitted projects independently
   of the compiler. Reuse the existing parsing, evaluation, storage and
   observation rules. Define types and expression forms once. Compose
   them recursively, with explicit rules for context-sensitive behavior.
2. State what the shipped implementation must do using
   [Correct](../../verification/phase3/P3Standard.lean) with a fixed
   language interpretation and installation. Keep the revision,
   invocation, host assumptions, validity domain and required behavior
   explicit. Vet additionally needs soundness of its claims about memory
   accesses, including the trace when it reports a violation.
3. Prove the correspondence. Phase 3 supplies statements and representative
   proofs. General discharge belongs to Phase 4.

The [general source interface](../../verification/phase3/P3GeneralSource.lean)
allows one interpreter to define the project instead of choosing a
specialized reader first. [Reuse](../../verification/phase3/P3GeneralReuse.lean)
is conditional on agreement over the entire overlap. Ordinary commands
may use the direct representation without reconstructing every private
compiler pass. Keep the five-pass worksheet for implementation evidence.
Both paths need independent source and installation definitions. The
general route retains every unsettled input and the rest of the original
goal. The [first shared value rule](../../verification/phase3/README.md#definitions-first-foundations)
now has coverage under binding, calls, branching and indexing. Continue
using both success and rejection controls. Measure combinations that need a special
rule, and distinguish missing semantics from missing proofs.

### Priority for ordinary build, run and vet

Use [the ordinary worksheet](../../verification/phase3/README.md#ordinary-commands-as-a-separate-proof-target)
to work on three commands while generation and editing have independent
counterexamples. [The equivalence](../../verification/phase3/P3ExtensionFields.lean)
keeps the whole theorem unchanged. The six fields cover success and
mandatory refusal for each of these commands when the entire source
decision is independent of the missing rules. Include every fair attempt
and recover behavior on one project across different caches. Bind the
[installation](../../verification/phase3/P3Provision.lean) independently.
Require one provisioned host where each of the six fields has an
[active request](../../verification/phase3/P3InstallDelivery.lean).
Require the same tool selection across retries. Verify that the
[observer can be removed](../../verification/phase3/P3HostTrace.lean)
without changing any established ordinary result. Both proof worksheets use the [process model](../../verification/phase3/P3ProcessHost.lean).
Its [command consequences](../../verification/phase3/P3ProcessDelivery.lean)
require child executions starting at the installed image, actual parent
continuations and a report assembled from an analysis within the same
process prefix. Both paths use [one compiler service](../../verification/phase3/P3Station.lean).
Derive [diagnostic packets](../../verification/phase3/P3OutputDecode.lean)
from the actual capture before [choosing a retry or repair](../../verification/phase3/P3OutputAccount.lean).
Resolve [unused names](../../verification/phase3/P3DeclProofs.lean)
against both the generated declaration and the original procedure.
Require the same [edit script](../../verification/phase3/P3RemapProofs.lean)
for both repaired bytes and subsequent source positions.
The procedure for rendering policy findings remains open.
[Image origin](../../verification/phase3/P3StationOrigin.lean) requires
a successful build in the same execution as each published or launched
image. A failed launch with a stale file cannot qualify. The occurrence and completeness of the modeled events in
production remain separate obligations.
Recheck the coverage split on any change to
the language definitions. Keep the remaining requests and the full
standalone and edit duties in the final theorem.

### Current checkpoint and handoff

[Standard.Correct](../../verification/phase3/P3Standard.lean) is the
outer statement. The reference specifies settings, valid behavior and
mandatory errors on raw requests. It has no parser or compiler argument.
The caller fixes the standard and external tools before choosing any
proof witnesses. [Standard.discharge](../../verification/phase3/P3Transfer.lean)
proves this statement under five independent source requirements, five
command requirements and the original operational obligations. The worksheet uses
[Reviewed.standard](../../verification/phase3/P3Reviewed.lean).
The assembly applies the [active supplemental readers](../../verification/phase3/P3ActiveSource.lean)
to the remaining source input before the driver and reference use it.
[Composition](../../verification/phase3/P3ExtensionTotal.lean) preserves
all previously settled answers. Closing all remaining source dependencies
would remove the open part of the ordinary command domain. The ordinary
and general duties would still require proofs.
The source rules include several executable grammars. They cover scalar
functions, nested blocks with storage and cleanup, and a subset of
[multi-file calls](../../verification/phase3/P3CallSyntax.lean) with
typed arguments, recursion, early returns and shared storage. They also
cover a subset of [multi-package imports](../../verification/phase3/P3PackageSyntax.lean),
[plain record layouts](../../verification/phase3/P3Types.lean) and
[generic specialization](../../verification/phase3/P3Instances.lean).
The [host work rules](../../verification/phase3/P3Schedule.lean) use
the same typed execution for closed, heap-free requests. One example
connects five nested or dependent evaluations and three inactive sites
to the ordinary command results. Activating an invalid read instead
requires all three commands to reject it at the original operand.
[Compile-time selection](../../verification/phase3/P3Choice.lean) now
precedes binding inactive code in the supported file, statement and
value forms. The [example](../../verification/phase3/P3ChoiceTests.lean)
checks the output before a threshold change and the required diagnostic
afterward. The [shared derivation](../../verification/phase3/P3CalibrationCases.lean)
checks reader priority, the phase of failure and the original byte span.
File selection based on imported values and general host expressions
remain open.
[Callback dispatch](../../verification/phase3/P3CallbackProofs.lean)
preserves purity through aliases, captures the selected value before
evaluating arguments and separates the checked nil trap from a failed
access. [Examples](../../verification/phase3/P3CallbackDelivery.lean)
connect reassignment, specialization, owned results and invalid
conversions to the ordinary command theorem. Full signature and
aggregate coverage remain open.
[Inline callback defaults](../../verification/phase3/P3DefaultProofs.lean)
preserve argument order and specialize a private helper only when needed.
[Source and command examples](../../verification/phase3/P3DefaultDelivery.lean)
distinguish explicit overrides from illegal captures of runtime parameters.
[After an edit](../../verification/phase3/P3EditedCommands.lean), the next
build or run must preserve the original behavior. A positive memory verdict
must still hold before the edit and a violation trace must have a matching
original witness. These consequences require the actual command laws.

[Declaration policies](../../verification/phase3/README.md#declaration-attributes-and-ordinary-calls)
now use original declaration identity for mandatory checks and edit
eligibility. [Path induction](../../verification/phase3/P3AttrProofs.lean)
rules out a forbidden operation in any reachable summary after a successful
graph check. General call effects and the completeness of the summaries
remain obligations. The [edit consequence](../../verification/phase3/P3AttrEdits.lean)
ties protected sites to the actual batch of changes. The inventory now
has 83 restricted source readings, two command policies and nine implementation
connections. Each source family has at least one reading. In particular,
[exact numbers](../../verification/phase3/P3NumberDelivery.lean) and
[explicit FNV64a on literal data](../../verification/phase3/P3ValueHashDelivery.lean)
both reach ordinary command obligations. This leaves open combinations
and unsupported forms within the families. The floating-point example
still witnesses dependence on an unfinished definition.

[Graph copies](../../verification/phase3/README.md#deep-copies-of-cyclic-record-graphs)
now read pointer fields from the heap and preserve paths through
repeated edges and cycles in the copied records. The examples connect
a successful clone and a stale alias to ordinary build, run and vet.
Other layouts, allocator failure and general readback remain open.

[Scoped arenas](../../verification/phase3/README.md#scoped-arena-lifetime)
have an independent block reading for context installation, allocation,
views and cleanup. The general lifetime proof covers arbitrary linked
arena stacks. The two closed examples connect the raw source to
ordinary command duties. Explicit allocators, failure and general
escape remain open.

[Constant strings and sequences](../../verification/phase3/README.md#repetition-and-sequence-concatenation)
add byte-accurate repetition, element selection across a chain and
preservation of nested views. The three ordinary commands now have fixed
source readings for the earlier repetition and concatenation examples.
[Interpolation](../../verification/phase3/README.md#interpolated-strings)
now connects field expressions, width, layout, heap storage and cleanup
to those commands. The kernel checks a trace with three observable calls
and the first invalid access through a released alias.
[Call composition](../../verification/phase3/P3RichChains.lean) places
the release after the outer consumer for arbitrary chains of unary calls
returning string headers. The check for named allocations covers the
caller of a checked function returning text.
[Bundled imports](../../verification/phase3/README.md#bundled-imports-and-allocating-helpers)
use the collection identity and each file's own scope. Selected and
wildcard calls now connect scalar printing and allocating format helpers
to ordinary commands. The examples preserve source order for named
arguments and distinguish a stale read from a cleanup omission.
[Integer slice and Boolean operations](../../verification/phase3/README.md#integer-slice-operations-and-boolean-reductions)
include ordered callback effects, signed sorting, reductions and the
original lifetime violation for a released alias.
[Collection comprehensions and sets](../../verification/phase3/README.md#collection-comprehensions-and-sets)
add live element reads, scoped iteration bindings, ordered effects,
spreads and duplicate-key selection. The ordinary vet consequences
exclude a safe verdict on a witnessed invalid read.
[Named zip views](../../verification/phase3/README.md#named-zip-views)
tie both forms of row access to the shortest extent, the offset in
the selected column and that column’s original permissions.
[Coverage totality](../../verification/phase3/P3DefinitionTotal.lean)
establishes a stable answer for every finite entry. The language book
is independent of its unfinished source input exactly when no such
entry delegates to that input. Printing a floating-point literal refutes this
condition even on the plain build, run and vet profiles.

[Ordinary vet](../../verification/phase3/README.md#evidence-behind-a-vet-verdict)
requires a decision consistent with the path queue in the same execution
as well as independent justification of any safety or violation claim.
Expose the original cause list and the three separate cleanup categories.
The production event extraction still needs a proof.

[Source classification by local steps](../../verification/phase3/README.md#source-classification-by-local-steps)
derives four of the five source requirements from a common path
obligation. Matching compile-time work permits internal delays and
requires the same ordered effects, values, state and failures. The
remaining path coverage and runtime relation are open.
The [operational interpretation](../../verification/phase3/P3RealizePlan.lean)
now derives from the same source input as the specification. This fixes
the choice of source classifier. There are proofs for the scalar route,
successful file walks, host execution and finite forward observations.
Equivalence for all executions still requires more work.

[Mixed-file replay](../../verification/phase3/P3ProjectReplay.lean)
derives the three regular command results from file lists, including a
restricted set of [native Odin procedures](../../verification/phase3/P3Companion.lean).
A helper keeps native bounds through specialization regardless of how
the Thor caller interprets an index. Full native syntax, interoperability
and interpretation of the emitted Odin are separate obligations.

[Record promotion](../../verification/phase3/README.md#field-promotion)
retains the original lexical cell and relative offset through nested
fields and writes. Build, run and vet consequences now include permission
and collision errors. Pointer and import promotion are still open.

[Typed iteration](../../verification/phase3/README.md#typed-iteration) separates
entry work from each test and visit. The source machine checks a
narrowed index only on entry to that iteration. The proofs distinguish
loop and switch exits while preserving pending cleanup. The ordinary
commands still need coverage of other iterable types and labeled jumps.

[Multiple results](../../verification/phase3/README.md#multiple-results-and-optional-control-flow)
cover direct plain-value producers and Boolean status. The unsuccessful
edge can run defaults, propagate current named slots, or trap. A reached
trap during required work identifies the request and the original helper
expression. Other status types, indirect calls and owned results remain
open.

[Caller metadata](../../verification/phase3/P3CaptureProofs.lean)
distinguishes an expression's spelling from its execution. Callback
conversion retains the captured position. The [delivery cases](../../verification/phase3/P3CaptureDelivery.lean)
cover the original line in ordinary and required compile-time calls.
General printing, forwarding, location fields and ABI restrictions remain open.
[Observable positions](../../verification/phase3/P3CaptureEdit.lean) give
a counterexample to `vet --apply` on the pinned compiler. The syntactic
edit and both source executions check in Lean. No legitimate map of
diagnostic positions can compensate for the changed output. Preserve this
requirement for all future commands and configurations.

[Result queries](../../verification/phase3/P3Query.lean) check a direct
call against the available signatures and record a concrete return type
without executing the call. The [examples](../../verification/phase3/P3QueryCases.lean)
distinguish an incompatible argument from a call with no return value.
[Operator evaluation](../../verification/phase3/P3ArithmeticCases.lean) adds
integer powers, fixed literal membership, ordered extrema and arithmetic
on plain integer records. The [specialization proof](../../verification/phase3/P3PredicateProofs.lean)
requires all constraints on the selected instance. The [diagnostic probe](../../verification/phase3/operator_diagnostics.py)
records the constant-exponent and compound-predicate discrepancies
independently of the source oracle. See the [limitations](../../verification/phase3/README.md#arithmetic-membership-and-constraints).

[Pure function ownership](../../verification/phase3/P3Owners.lean)
now covers a restricted fragment with borrowed inputs, local slices,
aliasing, explicit or deferred cleanup and forwarding. The
[exit proofs](../../verification/phase3/P3OwnerProofs.lean) account
for other live names at transfer. The [command derivation](../../verification/phase3/P3OwnerTests.lean)
uses two live returned owners. It also connects a failing execution
prefix to exclusion of a safe verdict in the early-release variant.
[Scope exit](../../verification/phase3/P3ScopeProofs.lean) reads the
final binding and preserves the value captured for return. The loop
rule requires the same ownership state at every back edge. Repeated
allocations within a pure loop, nested owners, host materialization and
general contracts remain open.
[Slice access](../../verification/phase3/P3Access.lean) now relates
per-name permissions to demands on formals across linked helpers. The
[finite path theorem](../../verification/phase3/P3AccessProofs.lean)
covers arbitrary graphs, including recursion, and
[diagnostic preservation](../../verification/phase3/P3AccessSound.lean)
rules out silent success on a represented conflict. Translation from
arbitrary source to those graphs remains open. Keep the
[runtime argument counterexample](../../verification/phase3/README.md#open-compiler-bug--runtime-slice-argument)
as a compiler defect.
The [direct contract rules](../../verification/phase3/P3ContractCheck.lean)
check both annotated definitions and their callers in the flat slice
fragment. [Command examples](../../verification/phase3/P3ContractTests.lean)
separate a broken promise in a procedure from a broken obligation in
its caller. [Wrapper inference](../../verification/phase3/P3RelayProofs.lean)
preserves the checked body and requires a pre-existing contract, even
through repeated parameter permutations. The [container effects](../../verification/phase3/P3Containers.lean)
distinguish a transfer to an empty slot or list, a failed insertion,
a drain and a consume. The [body rules](../../verification/phase3/P3RowPaths.lean)
now derive effects from resolved slot assignments, append tests, branches
and deletion loops. [Replay](../../verification/phase3/P3RowEffects.lean)
relates those effects to a caller's heap for a single formal. The
[command proof](../../verification/phase3/P3RowTests.lean) covers
mandatory rejection even for uncalled helpers.
[Closed callers](../../verification/phase3/P3RowApplications.lean)
now connect the actual caller syntax and helper paths to all three
commands. The [execution tests](../../verification/phase3/P3RowExecutionTests.lean)
check both results of appending to a full list and the lifetime of its
children during relocation. Partial initialization, fields, indirect
calls and general loops still need independent judgments. See [coverage and limits](../../verification/phase3/README.md#ownership-contracts-on-direct-calls).
[Signed sequence selection](../../verification/phase3/P3Subscript.lean)
covers integer slice indexing, observed endpoint order and window
authority. [Bounds failures](../../verification/phase3/P3Stops.lean)
have separate consequences for the published executable, shell status
and vet verdict. [Parallel assignments](../../verification/phase3/README.md#parallel-assignment)
now connect the source plan, original destination addresses, ordered
value effects, overlapping commits and multiple immutable diagnostics.
The model distinguishes scoped aliases from ordinary header swaps and
isolates a remaining contract checker limitation in the pinned compiler.
[Runtime selection](../../verification/phase3/README.md#runtime-selection-and-conditional-writes)
connects plain switch values, conditional writes, ternaries and interval
tests to the same machine. A skipped write preserves the surrounding
state and any recorded address effects. The pinned compiler sometimes
duplicates or widens the source sites for an immutable switch destination.
[Migrated files](../../verification/phase3/P3Migration.lean)
select the policy at the access in its defining file. Static errors in
this fragment require a diagnostic, while dynamic bounds failures stop
the checked execution. The [row execution](../../verification/phase3/P3RowTraceTests.lean)
also distinguishes releasing a table from reading a stale alias after
a drain. That failure trace uses a hand-built caller. The closed-file reader also handles a live row alias.
The [selection proof](../../verification/phase3/P3Profile.lean) derives
the same physical entry for changes to report detail or cache use with
fixed entry and collection mappings. [Report compatibility](../../verification/phase3/P3Presentation.lean)
excludes contradictory safe and witnessed unsafe results under the
command theorem. Strict lint policies and editing retain separate duties.
[The typed call proof](../../verification/phase3/P3TypeProofs.lean)
relates each requested specialization to its resolved signature and
preserves argument order at dispatch.
[Finite loading](../../verification/phase3/P3Discovery.lean) discharges the four
selection progress fields for any finite source store. The [bound driver](../../verification/phase3/P3Driver.lean)
also discharges the toolchain exit field. The [command proof](../../verification/phase3/P3EnvelopeRoute.lean)
establishes when generation omits the native launch. Six fields now have
proofs in the worksheet. The draft has 71 proof placeholders.
[Availability](../../verification/phase3/P3DriverRoute.lean) constructs a
load from a successful independent project derivation. [Missing imports](../../verification/phase3/P3MissingProofs.lean)
have an ordered rejection rule with a separate [packet reader](../../verification/phase3/P3DriverImports.lean).
The agreement of the two readers on every project remains open. The
[command consequences](../../verification/phase3/P3CallProofs.lean)
connect a deterministic source result to both native commands and
constrain the memory verdict. All remaining
rules must produce a [source plan](../../verification/phase3/P3Plan.lean).
The reference derives both observable behavior and the operations
examined by vet from [one execution](../../verification/phase3/P3Flow.lean).
[Source path replay](../../verification/phase3/README.md#evidence-behind-a-vet-verdict)
characterizes exactly which operation histories can justify a printed
failure and what a safe report requires on every finite prefix.
Source startup and the report witness both restrict stdin to bytes.
[Configuration eligibility](../../verification/phase3/P3VetConfigDelivery.lean)
adds a necessary condition for a definite verdict. Ineligible settings
require an undetermined report with ordered reasons on an otherwise
valid vet request. These settings do not limit standalone Odin's access
to the required collections.
[The common decision](../../verification/phase3/P3SameProject.lean)
applies across plain build, run and vet on the same inputs, even with
different cache histories. The [joint result](../../verification/phase3/P3Ordinary.lean)
now covers all verdicts and both outcomes of the source decision.
It requires agreement on every mandatory diagnostic and preserves
the distinction between a unique output and a set of permitted results.
[Both branches](../../verification/phase3/P3OrdinaryTests.lean)
are instantiated on source bytes. These are consequences of the
conditional compiler theorem. Translating every other language form into the right instructions
remains independent definition work.

[Statement.Full](../../verification/phase3/P3Statement.lean) is the
inner conditional goal for a particular operational interpretation.
[Work.discharge](../../verification/phase3/tasks.py) reduces this to
six auxiliary implementations and 67 proof fields. The kernel walk checks
projection use. [The work list](../../verification/phase3/handoff.py)
relates these fields to the 49 reviewed steps, 47 original bridges,
54 production facts, seven combinations and 94 rules.
A [definition inventory](../../verification/phase3/definition_map.py)
separately assigns all 94 rules to 41 families. It tracks which
source clauses and command or implementation definitions still need
review. Assigning a rule does not close it.

[Parallel mapping](../../verification/phase3/README.md#parallel-mapping)
connects integer jobs to the ordinary commands through a shared heap.
A finite schedule can establish a permitted outcome or a concrete
failure. A safe verdict still quantifies over all feasible prefixes.
Connect the wider shape judgments to actual dispatch, then relate the
worker traces to the native scheduler, allocation and context policies.

[Checked workers](../../verification/phase3/README.md#checked-worker-loans)
extend the source reader to one owned integer slice and direct
callbacks. Check compatibility over every prefix of accepted calls,
including deferred cleanup. Require the original task identity through
the matching wait or join. Keep all-schedule behavior distinct from
individual replays. Prove correspondence to real worker creation,
fallback, transfer, synchronization and failure modes. Generalize to
other payloads, indirect calls and nested work.

[Shared handles](../../verification/phase3/README.md#shared-handles-and-guards)
connect local aliases, guards and deferred releases to the ordinary
execution model. Arbitrary per-generation histories preserve the existing
ticket laws. This leaves general payloads and interprocedural and worker
contracts open.

[Cache correspondence](../../verification/phase3/P3CacheInterface.lean)
now has a local formulation equivalent to the three original duties.
The worksheet asks for replay of every decoded entry, termination and
fresh replies at all reached memo operations, and the isolated comparison
against actual execution. Keep arbitrary histories, including concurrent
and interrupted writes. [Trace erasure](../../verification/phase3/P3CacheErasure.lean)
requires the same sequence of actual requests and replies before and
after removing the observer on the ordinary command domain. Even
unqueried published entries matter under
the existing provenance requirement. The production codec and native
transitions still need to be bound.

[Exact generation](../../verification/phase3/P3Exact.lean) carries the
accepted source bytes to the native reader of the returned files. The
specific checked command must be usable with the retained options.
An unrelated cause in the paired invocation no longer counts. Compiler
fairness permits every finite prefix. Both bare and collection-aware
readings have explicit definitions and tests. The outer theorem fixes the
collection-aware policy for every input. [Collection preservation](../../verification/phase3/P3Paths.lean)
proves the adapter respects even a repeated explicit override. The observed
import failure occurs after successful collection lookup.

[Project syntax](../../verification/phase3/P3Syntax.lean) and
[adaptive reading](../../verification/phase3/P3Walk.lean) precede the
Thor judgment. For any admitted valid request the derivation must
succeed. The same ordered syntax trees must reach resolution and the
independent source judgment. `Reach.source` relates these trees to
dependency paths from the caller's requested root, including cycles.
No failed independent parse counts as agreement.

[Lexical selection](../../verification/phase3/P3Bindings.lean) requires the
observed slot for direct local assignments. [Compile-time work](../../verification/phase3/P3Host.lean)
has an unbounded operational meaning. [Admission](../../verification/phase3/P3Scope.lean)
fixes the readable source domain for each supported installation profile.
A search cutoff cannot exclude an input. A sole immutable assignment
requires the original use and declaration in a diagnostic.

### What can be assigned now

[The worksheet](../../verification/phase3/worksheet.py) gives one slot
per proposition, with the dependent types checked in Lean. The 67 pass
and delivery fields refer to one execution model. The five reference
fields are `literals`, `domain`, `settings`, `valid` and `invalid`.
The first covers all depths of a small grammar of integer locals in
branches. Its hypotheses require neither model acceptance nor termination.
The remaining four compare the model with the reference on arbitrary inputs.
The five [command laws](../../verification/phase3/P3Client.lean) require
a published executable, a launched program with correct shell behavior,
a justified memory verdict, refusal without delivery and
[correct source edits](../../verification/phase3/README.md#corrections-and-the-source-snapshot).
The edit law requires permission, matching prior bytes, semantic
preservation across configurations and a successful second ordinary
apply with no further writes. All 77 fields
are used in the present derivation.
`Sheet.exactSheet` proves equivalence in both directions for the general
construction. The draft uses `Sheet.forInstallation` over `Sheet.withLoader` to fix the driver,
input packet reader, projection, resource reader, delivered command and
ordinary flag selection and source classifier. Four inputs remain in the assembly, plus the
independent source continuation and trusted tool semantics. The development
check also exercises the reconstruction used in the draft without
admitting any proposition.

The [inspection pass](../../verification/phase3/P3Inspection.lean) fixes
the selected syntax before the remaining binder runs. Success gives
the ordered packets parsed from that snapshot. The [route theorem](../../verification/phase3/P3InspectionRoute.lean)
transports them to the selected physical files. It derives agreement on
the slot of every unconditional direct write in the lexical fragment.
Missing or conflicting records produce a model failure, which cannot
justify rejection of a user program. The remaining selection field
requires the actual reads and source locations. General binding and
correspondence with the Rust implementation still need work.

The [projection](../../verification/phase3/P3Projection.lean) now takes
a draft from the lowering pass and derives the candidate links, backing
observations and effective overlay files. It preserves upstream refusal,
failure and nontermination. A successful [publication](../../verification/phase3/P3ResourceDelivery.lean)
requires a unique output namespace and current physical responses for
the selected input files and directories. The [sender proof](../../verification/phase3/P3ResourceSend.lean)
carries the resulting bytes through all successful retry sequences.
The model compares finite file views. The planner still has to describe
the right roots and directory contents for every program, including
generated helpers and paths visible to the native compiler. Showing
that native links implement this view is a separate correspondence claim.

The [dependent default](../../verification/phase3/P3DependentProofs.lean)
covers a trailing result type computed from a scalar callback signature.
The proof keeps the type parameter in reflection and the witness call out
of runtime evaluation. Multiple outputs and arbitrary dependent expressions
still need source rules.

[Ordinary installation](../../verification/phase3/P3Installation.lean)
now binds support for build, run, vet, check and generation to one profile
per platform, tool and ordered collection list. [The joint theorem](../../verification/phase3/P3Joint.lean)
derives their agreement from a single physical selection. It still
distinguishes a checked rejection from intermediate invalid output.
[Arbitrary literal depth](../../verification/phase3/P3Floor.lean) uses
one platform and a constructed finite store, with no successful compiler
run as an input. [Ordinary behavior](../../verification/phase3/P3FloorDelivery.lean)
requires every literal-only member to produce a silent returning binary
on arbitrary arguments and byte input, with a safe or explicitly
undetermined vet verdict. All these results remain conditional on the open
obligations.

[Native command selection](../../verification/phase3/README.md#native-command-selection)
uses the delivered settings for the action, tool and entry. The regular
build, run and vet paths derive their option lists, including collection
paths. A publishing override only applies to publish. Keep this separate
from the standalone guarantee, which permits required mappings alone in
addition to the original settings. The [five-pass connection](../../verification/phase3/P3EnvelopeRoute.lean)
derives the selected settings from the caller directory and raw command.
The [switch projection](../../verification/phase3/P3Mode.lean) recovers
nine specific user switches in order from the final invocation, including
after a retry. The [attempt ledger](../../verification/phase3/P3ChildAccount.lean)
records every modeled invocation. The [route theorem](../../verification/phase3/P3ChildRoute.lean)
recovers the last successful Odin process for regular build, run and vet.
It covers both orders of serial and single-module retries and the limited
unused-local rewrite. The [transcript](../../verification/phase3/P3Carry.lean)
recovers the warning stream from each successful modeled native path.
[Report policy](../../verification/phase3/P3ReportCommand.lean) operates
on source-level rows and keeps the memory verdict separate from diagnostic
promotion. Establish agreement with production CLI selection,
installation, process observations, diagnostic decoding, declaration
metadata, source maps and policy checks before discharge.

Check the remaining inputs with
`python3 verification/phase3/handoff.py --status`.
Generate the draft with `python3 verification/phase3/check.py --worksheet`.
Its proof placeholders are for editing only. See the
[handoff instructions](../../verification/phase3/README.md#proof-worksheet)
before assigning any proof.

[Per-request definition dependence](../../verification/phase3/README.md#does-this-source-still-depend-on-a-missing-definition)
separates missing readings from unproved correspondence. Agreement
of all completions on one request does not imply that the existing
reading is correct or that its production correspondence is proved.

**Phase 3 remains open.** Complete the judgments after parsing, the
selection of host work, native Odin interpretation and toolchain model.
Check each production fact and the actual reach of the rule-specific
statements. The [source location edit](../../verification/phase3/README.md#open-compiler-bug--edits-that-move-observable-lines), unused local, generated import and
[recursive record](../../verification/phase3/README.md#open-compiler-bug--recursive-value-layout)
counterexamples remain separate repairs. Update the reviewed revision after the repairs.
A theorem on a different source revision requires a new audit.

## Phase 4 — proof completion

Fill the reviewed proof bodies. No definition, scope, statement, axiom or
budget changes to obtain a proof. Check batches in dependency order.
Keep a reproducer for a false claim and continue independently. Fix a
compiler error or correct a specification only through separate review
and rerun the affected proof checks. Finish with a cold rebuild, full
dependency inspection and no remaining admissions.

## Phase 5 — independent audit and release

Compare the actual language contract and shipping source against the
interpretations. Audit the complete register, assumptions, observations,
rejections, native coverage, proof terms and extraction process. Exercise
deliberately faulty transformations and stale, omitted and weakened inputs.
Require the exact closed theorem and reviewed evidence in release checks.
Keep the existing release scope until this review succeeds.
