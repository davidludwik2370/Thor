# Step B — state what the shipped compiler must implement

<!-- practical-9-rest -->
## Practical verification · Step 9.2–9.10

2026-12-26 18:33 UTC · [Step 9 proof list and completion criteria](../phase3/practical-proofs.md) · **100%** of Step 9 · Estimated active time remaining **0 minutes**.

[Practical Step 9 is complete](../phase3/practical-proofs.md#reassessment-after-910). A clean Lean rebuild reproduced [168 general lemmas and 62 concrete checks](../practical/selected.json). The ownership oracle matched 2,789 finite rows. The [extended replay](../practical/release.json), [375 extra cold/warm pairs, 83 direct observations and four new altered compilers](../practical/selected-runs.json) passed. All 101 focused regressions and 30 final inventory and replay tests passed, with overlapping coverage. The [scope and reassessment](../phase3/practical-roadmap.md#reassessment-after-step-9) leave the 189 model obligations, external interpretation, observer and 28 production proofs open. This is the final practical milestone.

The percentage measures ten equal milestones, with partial credit for checked subclaims. Production correctness remains a separate open obligation. Local macOS ARM64 only.
<!-- /practical-9-rest -->

<!-- practical-9-1 -->
## Practical verification · Step 9.1

2026-12-26 16:56 UTC · [Step 9 proof list and completion criteria](../phase3/practical-proofs.md) · **100%** of the pilot · Estimated active time remaining **0 minutes**.

[9.1 results and limits](../practical/ownership.md) · [Checked inventory](../practical/ownership.json) · [Reassessment](../phase3/practical-proofs.md#reassessment-after-91). Lean checked 48 general lemmas and 24 concrete declarations. All 2,789 finite comparisons, 380 cold/warm compiler pairs over 1,224 programs, both altered joins and the focused regressions passed. No search limits changed. A stale input can still stop vet at a checked helper’s entry before it has a trace for the actual read. No production slot was closed.

The initial 9.1 estimate of 20–50 more active hours is historical. See the latest Step 9 checkpoint above.

The percentage measures pilot milestones. Production correctness remains a separate open obligation. Local macOS ARM64 only.
<!-- /practical-9-1 -->

<!-- practical-4-8 -->
## Practical verification, Steps 4–8

2026-12-26 07:59 UTC · [Roadmap](../phase3/practical-roadmap.md) · **Step 8 · 100%** · Estimated time remaining **0 min** for this step and **0 min** through Step 8.

4. [Independent comparisons](../practical/comparisons.md) passed 1,170 cold/warm pairs before and after the fixes. All 23,040 Thor output rows and 1,920 independent Odin rows matched. Unsupported flags and undetermined vet results are counted separately. The earlier optimized diagnostic failure reproduced.
5. Complete. [Equivalent programs and controls](../practical/comparisons.md#step-5--rewrite-side-conditions) passed 170 pairs and 6,640 expected observations, including all 21 pairs of rules and four counterexamples.
6. Complete. [1,224 bounded ownership cases](../practical/bounds.md) passed on all five profiles with both cache histories. Of the distinct cases, 288 must execute both routes and 936 must be rejected. No search limits changed. The ordinary Mac shell command confirmed both compiler fixes.
7. Complete. [Mutation controls](../practical/mutations.md) caught four of the initial five incorrect compilers. Added repetition probes caught the survivor. All three reserved changes were detected, the comment control matched and no change was unbuildable or inconclusive.
8. Complete. [Fast and release checks](../practical/replay.md) passed, including fresh diagnostic and value replays. [Six reports](../practical/release.json) were reconciled with raw observations. All 1,462 selected native tests passed without retries or skips, including 1,123 release methods. The mode matrix has 112 passes and eight expected option rejections. The Lean audit checked 4,283 theorem entries. All 405 comparisons agreed. Fresh and saved project replays agreed on 17 verified and 35 unsupported. [Next step and limits](../phase3/practical-roadmap.md#reassessment-after-step-8). No universal proof claim or change to proof counts.

Estimates cover implementation and local validation. Percentages refer to the current task, never a share of language correctness. This run uses macOS ARM64 only.
<!-- /practical-4-8 -->

<!-- practical-step-3 -->
## Step 3 — compositional program generation

2026-12-26 06:19 UTC · [Roadmap](practical-roadmap.md) · **5/5 checkpoints complete (100%)**. Estimated active time remaining **0 min**.

1. Scoped generation to typed calls, ownership and aliasing, evaluation order and early returns.
2. Implemented deterministic trees, both input routes, finite effect traces, lifetime checks, native allocation tracking, seed replay and a batched compile-time observer.
3. Classified missing cleanup, released reads and results, type errors and scope errors independently. Seed 0 exposed an optimized build diagnostic mismatch. A hand reduction and direct Odin comparison isolated an unsupported build flag passed to the auxiliary check.
4. Corrected the auxiliary option filter. The original seed and its six-line reduction now report the scope error under optimization. All 82 focused tests and 84 audit tests passed. Verified both failure and success from a project with the ordinary `~/Thor/thor` command. Fresh and saved replays agree on 52 projects (17 verified, 35 unsupported).
5. All 7,680/7,680 route observations and 600/600 expected rejections matched across 40 Mac configurations. [Results and reproduction](../practical/generation.md) · [Machine evidence](../practical/generation.json). Lean checked 4,283 theorem entries and 604 structure constructors. All 405 compiler comparisons agreed. All 1,462 selected native methods passed on the first run. Of 120 command cells, 112 passed and eight were expected unsupported vet options. Two captures of the refreshed [baseline](../practical/baseline.md) matched byte for byte.

The original test draft placed one cleanup diagnostic one line too early. Corrected the expected line against the source and verified that the diagnostic survives alongside the scope error. The Part C review digest is now `8f3f10afd23adbd70c40d2bef3cfc5dae6f40a0b8b08b8d8dbccddbbac744e06`. The initial Step 2 capture remains under `dist/validation/practical-step2/first-baseline.*`. Raw Step 3 evidence is under `dist/validation/practical-step3/`. This run covers macOS ARM64 only. Step 4 is next.

Progress measures this task only. The conditional statement and strict production gate remain unchanged.
<!-- /practical-step-3 -->

<!-- practical-step-2 -->
## Step 2 — measurable verification coverage

2026-12-26 05:14 UTC · [Roadmap](practical-roadmap.md) · **5/5 checkpoints complete (100%)**. Estimated active time remaining **0 min**.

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

2026-12-26 04:08 UTC · [Nine-step roadmap](practical-roadmap.md) · [Proof inventory](conditional-step-b.md) · **Step 1 complete, 4/4 review checkpoints (100%)**. Estimated active time remaining for Step 1 **0 min**.

1. Reused the checked implication for one fixed set of external meanings. No new trust or Lean axioms.
2. Saved the revised roadmap, scope, acceptance criteria and restrictions.
3. Mapped the shared observer, 28 open proofs and nine priorities. All 104 focused tests passed.
4. Rechecked 380 pinned compiler inputs, six binding reviews, 374 statement modules and 22,380 theorem declarations with dependencies across 648 modules. Seven altered statements rejected. Strict gate refused production approval as expected. Focused Mac validation only. The longer general workbench was stopped before finishing unrelated example checks.

Local evidence for Step 1 is in `dist/validation/phase3-proof-sheet/conditional/{focus,tests,strict}.log`.

Strict B10 stays open at 3/5 milestones. No production proof or ETA. The previous investigations below are historical.
<!-- /practical-step-1 -->

## B10 — minimum proof-only handoff

<!-- ir-review -->
2026-12-26 03:14 UTC · [Lower-level assessment](b10/lower-level.md) **5/5 (100%)**. Estimated active time remaining **0 min**. Finished before the 06:53 UTC cap.

1. Identify usable models and preserve exact inputs — done.
2. Inspect the actual release representation — done.
3. Test scalar parsing and vet classification — done.
4. Test effectful code and coverage limits — done.
5. Reassess strict B and check the evidence — done.

Completed in about 21 minutes, below the cap. The optimized parser and vet region support focused checks. The whole release and host effects still lack adequate semantics. Replayed 29 checks and four negative controls, checked 90 native builds and passed 102 focused tests. The production gate still refuses completion. Strict B10 remains 3/5 by milestones. No full Step B ETA.
<!-- /ir-review -->

<!-- extraction-review -->
2026-12-26 02:51 UTC · [Extraction assessment](b10/extraction.md) **5/5 (100%)**. Strict B10 still **3/5**. C remains on hold.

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

The [call and exit review](b10/rules.md#rust-call-and-exit-rules) is complete.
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
Rust source and host behavior. The [artifact assessment](b10/rules.md#artifact-assessment)
rules out relying on a build record alone. No reliable full B10 ETA.

2026-12-24 22:13 UTC · **B10 audit completed for fixed external meanings. Step B remains open.**

Three of five strict milestones are complete by count (60%). The earlier
80% counted the adapters as complete bindings before the counterexample.
Both adapters work, but they still require independent judgments. This
count measures B10 milestones only. It is not an estimate of total
compiler proof effort.

| Milestone | Result |
| --- | --- |
| [B10.1](audit/trust.md) | Reviewed the external inputs and excluded Thor results and proof evidence. |
| [B10.2](b10/HostRust.lean) | [Checked](b10/HostRustCases.lean) physical tool lookup, distinct Rust starts, script output and illegal transitions. Host and Rust meanings remain open. |
| [B10.3](b10/TargetOdin.lean) | [Checked](b10/OdinCases.lean) job identity, dependency reads, [source operations](b10/InheritedOdin.lean) and storage publication. Odin meanings remain open. |
| [B10.4](b10/ProofHandoff.lean) | Lean proved exact equivalence of the 29 slots and the production statement, then derived the independent guarantee. |
| [B10.5](b10/review.json) | Froze the conditional statement. [Controls](b10/HandoffCases.lean) show why even nonempty examples and all provider laws are insufficient. |

Local Mac verification passed the 374-module statement review, all six
binding checks, 380 source inputs, a 719-module focused kernel walk
(27,048 theorem declarations), 102 tests and seven deliberate negative
variants. The broader pass compiled 1,531 dependency and workbench modules
before the added handoff and worksheets. The final inspection checked
38,908 theorem declarations and their dependencies across 1,395 imports.
The release guard still exits 1. See [audit details](b10/README.md).
Logs are in `dist/validation/phase3-proof-sheet/b10`.

The subsequent focused review checked 27,137 theorem declarations
across 724 modules, 38 Lean controls, all six binding reviews, 380
pinned inputs, the 374-module statement review and the same 29 slots.
All 102 focused tests passed. The expected release refusal still exits 1.
The [independent rule plan](b10/rules.md) records the cost, countermodel,
local Cargo comparisons and remaining work. No compiler changes.

## Step B completion audit

2026-12-24 21:01 UTC · Five audit stages complete · Local Mac only. Estimated remaining active audit time 0 minutes, excluding repairs and production proofs.

| Audit stage | Complete | Estimated work left |
| --- | ---: | --- |
| 1. Independent user guarantee | 100% | Done |
| 2. Sufficiency proof, no admissions | 100% | Done |
| 3. Consistency and negative controls | 100% | Done |
| 4. Observer and proof dependency inventory | 100% | Done |
| 5. Automated check and specification freeze | 100% | Done |

The conditional sufficiency theorem passed without admissions. The corrected exit requirements, 374-module statement review, 719-module kernel check and 101 focused tests passed. Nine incorrect variants were rejected. The production declaration still requires an independent deployment, Rust and Odin interpretation before a proof-only handoff. No ETA is assigned to that separate work.

[Audit record](b-completion-audit.md). Step B remains open.

## B9.4 — external definitions and final audit

2026-12-24 05:52 UTC · Local Mac only. Estimates cover remaining active work on each substep, excluding proofs.

| Substep | Complete | ETA |
| --- | ---: | --- |
| a. Deployment and Cargo | 100% | 0 min |
| b. External operations | 100% | 0 min |
| c. Integration and audit | 100% | 0 min |

B9.4a–c finished in about 56 active minutes on this Mac. The audit checked 38,701 existing theorem declarations and their dependencies, matched 380 pinned inputs, passed 98 tests and rejected 27 deliberate changes. **Step B is still open.** The standalone declaration requires `documented : ReferenceRules` independently of its observer and 27 proof slots. The next task is to identify or define the intended deployment and external language primitives. No reliable ETA for that separate work yet.

[Roadmap](../../docs/validation/translation-phase3.md#b94--external-definitions-and-final-audit). Proof work remains open.

## B9.3d — final statement audit

2026-12-24 04:41 UTC • **100% of the B9.3d integration and audit**. About 16 active minutes on this Mac, 0 remaining for this review. All 380 inputs matched. Checked 26,928 declarations across 710 modules, passed 98 tests and rejected 32 deliberate changes. Step B still needs an independent external interpretation before only the observer and 27 proofs remain. No reliable ETA for that binding yet.

[Revised roadmap](../../docs/validation/translation-phase3.md#b9--final-statement-before-the-proof). Production proofs are open.

## B9.3c — production correspondence

2026-12-24 04:24 UTC • **100% of the B9.3c statement**, 0 minutes remaining. About 15 active minutes on this Mac. The six correspondence duties elaborated with sorry in a separate worksheet. Verified all 380 inputs, checked 26,928 theorem declarations and dependencies in 710 modules, passed 97 tests and rejected all 21 deliberate changes. B9.3d still needs to integrate and audit the statement for the fixed external interpretation. Estimate 15–30 active minutes for that review if it reveals no additional definition gap.

[Revised roadmap](../../docs/validation/translation-phase3.md#b9--final-statement-before-the-proof). B9.3d remains. Production proofs are open.

## B9.3b — independent external contracts

2026-12-24 03:48 UTC • **100% of B9.3b**. 0 minutes remaining for this stage. About 16 active minutes spent locally. The revised roadmap and service contracts are saved. Lean checked 26,903 theorem declarations and dependencies across 708 selected modules. All 380 inputs matched, 97 tests passed and all 13 deliberate changes were rejected. The three nonempty-domain proof slots were checked separately with `sorry` and remain open. B9.3c must fix the external meanings independently and link the actual revision. No reliable ETA yet for the full handoff.

[Revised roadmap](../../docs/validation/translation-phase3.md#b9--final-statement-before-the-proof). B9.3c and B9.3d remain. The 21 draft proof obligations are open.

## B9.2 — production theorem statement

2026-12-24 03:21 UTC • **100% of the draft and signature checks complete**. 0 minutes remaining for that scope. Independent production binding remains open with no reliable ETA. The B9.3 review remains.

About 12 active minutes on this Mac. Lean checked the joint declaration with two temporary data parameters. The 97 selected tests passed, eight incorrect variants failed and the focused kernel audit covered 26,678 declarations in 699 modules. Without the temporary parameters Lean rejects both missing names. The next check must establish independent reviewedRust and reviewedWorld definitions before a proof-only handoff.

[Revised roadmap](../../docs/validation/translation-phase3.md#b9--final-statement-before-the-proof). All 21 proof duties remain open.

## B9.1 — trusted environment

2026-12-24 03:08 UTC • **100% complete**. 0 minutes remaining for B9.1. B9.2 and B9.3 remain.

B9.1 took about 19 active minutes. The pinned build, loaded image, defined Rust execution and Thor-specific observation correspondence are four new goals alongside the original 17. Checked 380 inputs, 96 tests, ten rejected mutations and 26,678 theorem declarations in 698 selected modules on this Mac. B9.2 must use the independently fixed external interpretations for both Contact and Shipped. The generic Odin law alone cannot identify a real Rust toolchain.

[Revised roadmap](../../docs/validation/translation-phase3.md#b9--final-statement-before-the-proof). All 21 proof duties remain open.

## B8 — compatibility and assumptions audit

2026-12-24 02:26 UTC • **100% complete**. B8 complete, 0 minutes remaining. This estimate covers B8 only. The 17 proof obligations remain open.

Finished the scoped compatibility repairs and external assumption review on this Mac in about 49 active minutes. 519 distinct tests passed. Lean checked 27,915 theorem declarations and their dependencies across the selected 795 modules. The binding check rejected all five deliberate changes. The ordinary ~/Thor/thor command passed the project checks. Full Phase 3 replay and the production proof remain separate.

[B8 review, results and remaining scope](b8-audit.md). The revised Part C digest is
`6a8e9cdcbab2f0bd339373bff275e64403e65fa86f58952cc54dcb8a3d68bb74`.

## B7 — compiler discrepancies

2026-12-24 01:27 UTC • **100% complete**. B7 complete, 0 minutes remaining. This estimate covers B7 only. The 17 proof obligations remain open.

Finished the five B5 and B6 compiler repairs on this Mac. The optimized build passed 196 selected tests. Two independent historical compatibility probes still fail for read-only arguments through `#runtime`, negative exponents and a compound predicate span. The public statement is unchanged.

[B7 changes, validation and remaining issues](compiler-repairs.md). The B7 Part C review digest was
`11b8bbc64568e66200ed6a11e0332971d65e6a7521bfd9bf0b89c4c17a446160`.

## B6 — definition repairs

2026-12-24 00:45 UTC. **100% of B6** by work estimate. B6 review finished. **0 minutes remaining for B6.** All 17 proof fields remain open.

B6 took about 40 active minutes. All six definition changes and the final audit are complete. The 125 selected tests passed. The combined Lean audit covered 878 modules. The compiler counterexamples remain open, including a misplaced diagnostic for `x y`. No production code changed.

| Stage | Scope | Status |
| --- | --- | --- |
| B6.1 | Compound assignment and destination evaluation | Reviewed |
| B6.2 | Temporary interpolation and enclosing evaluation | Reviewed |
| B6.3 | Positive grammar diagnostics | Reviewed |
| B6.4 | Generic library contexts | Reviewed |
| B6.5 | Static choices and log correlation | Reviewed |
| B6.6 | Rejection before linking | Reviewed |
| B6.7 | Reaudit and regression checks | Reviewed |

See [B6 repairs, results and remaining limits](claim-repairs.md). The ETA for proving the full statement is still unknown.

## Step B statement history

As of 2026-12-23 23:02 UTC, **5 of 5 statement checkpoints complete**.
**B5 audit 100%. Remaining B5 time 0 minutes.** B5 took about 22 active
minutes. This measures statement and audit work only. All 17 proofs
remain open. The [88/88 score](source-progress.md) measures A only.
The [audit](claim-audit.md) found outstanding definitions and compiler
counterexamples. There is no defensible ETA for a closed proof yet.

| Step | Exit criterion | Status |
| --- | --- | --- |
| B1 | Write the top-level Lean proposition with the original domain and observations. | Complete as a statement with two named inputs |
| B2 | Trace its dependencies. Identify each fixed definition, trusted operation and missing definition. | [Complete](claim-dependencies.md) |
| B3 | Bind both inputs using existing definitions wherever possible. Define any missing semantics. | [Complete as definitions](claim-dependencies.md#b3-result) |
| B4 | Specialize the theorem to the reviewed definitions. Leave only propositions as proof holes. | [Complete as a statement](P3FinalShipped.lean) |
| B5 | Audit the specialized statement against the original goal, including counterexamples, missing cases and circular assumptions. | [Audit complete, gaps found](claim-audit.md) |

## B5 audit result

The [audit](claim-audit.md) maps all 17 fields to the original goal and
answers the B2 review questions. The public statement stays the same.
The installation now distinguishes available resources. The model checks
unfinished expressions and file dialects, and distinguishes procedure
references from invocations. No production code changed.

**Next dependency.** The proof-only handoff remains blocked. Start with
[the source gaps](claim-audit.md#where-proof-alone-is-insufficient).
Keep the standalone and edit requirements intact. Correct the compiler
counterexamples separately and independently justify the intended external
installation before claiming production coverage.

Lean checked the revised definitions, dependency and binding inventories,
both worksheets and 1,074 theorem declarations and dependencies in the
selected modules. All 380 pinned inputs matched. Omitting any one of the
17 fields failed. Five weakened top-level statements and five altered
obligation types failed too. The 104 supporting tests and 10 focused
compiler characterization tests passed on the Mac. The independent
[compatibility checks](claim-audit.md#independent-compiler-counterexamples)
still fail. Production approval remains closed.

## B4 result

**B4 complete (100%).** [Shipped i](P3FinalShipped.lean) states
`Claim (sourceFor i) (reviewedStation i)`. Fix the external installation
`i` independently under the [trust boundary](claim-dependencies.md#b4-result).
Neither coverage nor successful compilation is a premise. The draft
contains six coverage and eleven command proof holes. No proof of compiler
correctness is claimed.

## B3 tracking

Started 20:48 UTC. **100% complete**. No remaining B3 definition work.
The local Lean baseline for the compositional definitions and B1 passes.
Count only checked bindings. The weights estimate definition work, not
proof coverage. The source and installation rows refer to [B2](claim-dependencies.md).

| Binding | Weight | Earned |
| --- | ---: | ---: |
| S1 originals and early errors | 10 | 10 |
| S2 declarations and scopes | 10 | 10 |
| S3 syntax and calls | 15 | 15 |
| S4 static inputs | 10 | 10 |
| S5 values and services | 10 | 10 |
| S6 shared execution and ownership | 10 | 10 |
| S7 entry and public identity | 5 | 5 |
| S8 diagnostics | 5 | 5 |
| Installation, including shared native semantics | 20 | 20 |
| Joint definition and dependency checks | 5 | 5 |

Both definitions type-check for the same installation. Lean checked 200
regression conditions, both inventories and 1,065 theorem declarations
with their dependencies in the selected modules. Two deliberately changed
binding checks failed as expected. All 97 supporting Python tests passed.
The original draft retains 17 proof holes.

## B2 result

The [inventory](claim-dependencies.md) groups the missing information by
source and installation. The [Lean check](claim-inventory.lean.in) traces
the statement independently of proof worksheets. At B2 it checked 43 boundary
records and the distinction between inputs and proofs. Four deliberately
changed drafts failed as intended. They added a new input, changed data
into a proof, removed the packet dependency and made source coverage
depend on the tested compiler revision. The 17 draft holes are unchanged.

## B1 result

[Final.Claim](P3FinalClaim.lean) takes a source relation and an installation.
The intended statement now has the form
`Claim (sourceFor i) (reviewedStation i)` for the intended installation `i`.
Neither choosing some convenient installation nor claiming every possible reader works would
answer the question.

- **Coverage** starts at [Scope.Entry](P3Scope.lean). Every supported request
  must have a reading. Every reading must be grounded and classified.
  [Specification](P3GeneralSpecOutcomes.lean) supplies the abstract judgments.
  A mandatory fault requires a report. All readings must agree on the command
  settings, outcome and observable meaning, including memory verdicts and
  fault traces. Only a derivation of static divergence can leave an admitted
  request without a decision. Runtime nontermination stays observable.
- **Commands** uses [Standard.Correct](P3Standard.lean) unchanged, with the
  reference derived from those same readings. It covers direct standalone
  Odin with required collection paths, checked commands, executable delivery,
  run behavior, vet verdicts, diagnostics and edits. Every permitted run
  must respect allowed observations and preserve required choices.
  [Vet soundness](P3Verdicts.lean) allows an undetermined verdict.

Keep the public statement small. Reuse the existing command definitions
and separate proof strategies from missing definitions. A full evaluator,
a second copy of the command rules and a proof per compiler pass are
unnecessary for writing this statement. The 17 fields and the older
implementation worksheet overlap. Do not add their counts together.

## Evidence and reproduction

Run `python3 -m verification.phase3.check --claim-worksheet` from the
repository root to print the draft. Lean checks the open term with
one installation and 17 `by sorry` placeholders. It declares no theorem.
The normal check rehearses the same fields without admissions. The
[definition check](claim-bindings.lean.in) pins the exact application
of both B3 inputs. The release gate remains closed.

At B4 the 380 embedded compiler inputs matched the checkout. Lean checked
both worksheet forms, the dependency inventories and 1,065 existing
theorem declarations with dependencies across the selected modules.
Dropping each field separately gave 17 matching missing-field errors.
The definition check rejected five altered statements that split or
chose installations, assumed coverage, omitted coverage or omitted
commands. All 104 local supporting tests passed. No full production
audit, compiler changes or remote runs were part of this checkpoint.
