# Compiler verification priorities

[Restart checkpoint](../../docs/validation/translation-progress.md) · [Previous hardening work](hardening-roadmap.md)

Focus on finding incorrect translations and incorrect safety decisions. Preserve existing search limits, the checked caller contract and the distinction between finite evidence, Lean proofs about models and proofs about production. Estimates are active engineering hours, excluding release waits. Use targeted checks during development.

| Priority | Work and completion criteria | Hours |
| --- | --- | ---: |
| 1 | Independently check the evidence behind real checked `fn` and `vet` decisions. Derive expected paths and targets separately, validate live owners at accesses, transfers, required cleanup and proof reuse in context. Reject deliberately incomplete or altered evidence, identify unsupported cases explicitly and retain repeatable release checks. Keep this work out of ordinary builds and runtime. | 8–20 |
| 2 | Resolve or classify the remaining generated memory cases. Start with 48 sliced callback tables, then 12 stale inputs versus traps, 8 ambiguous stops and 8 arithmetic traps. Keep incomplete reasoning distinct from bugs. | 3–8 |
| 3 | Generate deeper reproducible combinations including nested loops and early exits, generic callbacks returning owned aggregates, mutation and defer, `#run` versus runtime, package boundaries and incremental edits. Reduce mismatches into permanent tests. | 5–12 |
| 4 | Extend independent translation checks to computed subscripts such as `a[i+j]` and symbolic lengths such as `[N+1]T`. Check behavior, order and failure locations against independent predictions. | 8–20 |
| 5 | Reaudit open model and production obligations. Close high-value mathematical gaps with reusable proofs and negative controls. Report exactly which assumptions remain. | 8–20 |
| 6 | Investigate intermittent Odin backend crashes including type generation and `escape_group_worker`. Preserve reproductions, concurrency coverage and first-failure logs. Confirm repairs without masking failures through retries. | 3–8 |

These priorities leave the universal production theorem and external language interpretation open. Reassess after each priority using new evidence.

[Stage 1 implementation and replay scope](../practical/safety-evidence.md)

[Stage 2 results and limits](../practical/memory-differential.md#sliced-callbacks-and-bounds-traps) · 56 additional decisions across 912 procedure calls. The remaining 20 require specific explanations. No search budgets changed.

[Stage 3 comparison and regressions](../practical/deep-ownership.md) · 16 generated function configurations and 36 caller pairs, including isolated cache comparisons after equal-length edits.

## Priority 4 · Independent indexing checks

[Stage 4.1 audit](../practical/indexing-audit.md) · [Existing independent checks](../practical/independent.md) · [Progress and ETA](../../docs/validation/translation-progress.md)

**4.1 complete.** The [64-case baseline](../practical/indexing-audit.jsonl) records 21 verified cases, 41 unsupported cases and two mismatches. Carry the direct named-constant read into 4.2 and the compound store into 4.5. Both have matching native observations. Keep the original results available for comparison as the model changes.

**4.2 complete.** [Computed scalar reads](../practical/independent.md#computed-scalar-reads) now cover resolved arithmetic, capture modes, repeated operands, grouping and fixed-array constant folds. Live and saved replays of the same 64 inputs agree on 46 verified, 17 unsupported and one compound-store mismatch. The named-constant mismatch is fixed. All 46 altered outputs in the expanded independent panel were rejected.

**4.3 complete.** [Computed array lengths](../practical/independent.md#computed-array-lengths) now distinguish a binding from a reference and evaluate local and result lengths separately for every selected call. Both paths verified 53 of the same 64 inputs, up from 46. Ten inputs remain unsupported and the known compound-store mismatch is unchanged. The separate panel verified 43 of 44 programs and rejected all 58 edits. Carry the generic body reads into 4.5–4.6.

**4.4 complete.** [Evaluation order and exactly-once execution](../practical/independent.md#evaluation-order-and-exactly-once-execution) now have a trace law for computed indexing, explicit rules for failed lookups and short-circuiting, and native effect comparisons. Both readers handle by-value rows, mixed captures and explicit indexed returns. All 64 baseline outcomes matched 4.3. The expanded panel verified 52 of 53 inputs and rejected all 75 edits. The compound assignment discrepancy carried into 4.5.

**4.5 complete.** [Combined indexing operations](../practical/independent.md#combined-indexing-operations) cover computed fixed-array destinations, ordered and overlapping writes, nested bounds, negative folds and slices. The independent reader now handles the compound store and preserves native range-bound stores. Both paths verified 59 of the original 64 inputs with no mismatch. The separate panel verified 68 of 69 programs and rejected all 96 changed outputs. All five remaining audit shapes matched native expectations in three profiles. Carry the two still-generic reads into 4.6. Keep the unsigned subscript and the two ordinary switch cases visible for the 4.8 review.

**4.6 complete.** [Symbolic lengths in generic reads](../practical/independent.md#symbolic-lengths-in-generic-reads) now link each read to the selected extent and scalar element type. The original audit gained both generic reads, reaching 61 of 64 with every earlier success preserved. Two ordinary switch forms and an unsigned index remain for 4.8. The separate release panel verified 78 of 79 inputs on both paths, preserved the expected stop for a new compound-result case and rejected all 118 edits. [Native comparisons](../../tests/test_symbolic_lengths.py) checked staged and runtime calls, aliases, cache edits and bounds failures.

**4.7 complete.** [Diagnostics and command consistency](../practical/independent.md#diagnostics-and-command-consistency) distinguish compiler rejection, required evaluation failure, runtime traps, unsupported verification and altered output. The two verification paths agreed on exact source ranges for 13 changed outputs. CLI and TLS checks covered edits, cross-file notes and recovery. The proof boundary and search limits stayed fixed. Next consolidate the panel and compare all survey rows in 4.8.

**4.8 complete.** The [release audit](../practical/independent.md#release-audit) includes all 64 [original sources](../practical/indexing-audit.md#48-comparison), their 87 changed outputs and the 44 local pairs. The same 61 sources verified in two runs on both paths. All 21 original successes held, 38 stops resolved and both mismatches cleared. The panel now checks 133 distinct programs, with 129 verified, four expected stops and all 184 edits rejected. Native observations matched for all 64 survey inputs in three profiles. The unsigned index, two ordinary equality arms and a generic record read remain located reader limitations. No change to search budgets or production code.

These were the substeps for priority 4. The previous hardening roadmap's stages 4 and 4.5 established the starting panel. Preserve its successful cases, unsupported-case expectations and altered-output controls until each change has been reviewed.

| Step | Deliverable | Completion check |
| --- | --- | --- |
| 4.1 | Audit the existing coverage of indexing and array lengths. | Identify what the language allows, what each reader and model can express and what the tests actually establish. Record reproducible successes, stops and handoffs. No implementation changes. |
| 4.2 | Model computed scalar subscripts. | Independently recover and compare expression structure, operands, signs and precedence for forms including `a[i+j]` and `a[i*2-1]`. Check source and emitted Odin on live and saved paths. |
| 4.3 | Model symbolic length expressions. | Distinguish binders, references and computed extents. Specialize `[N]T` and `[N+1]T` per call. Reject inconsistent bindings and avoid inventing layouts for unresolved or invalid lengths. |
| 4.4 | Check evaluation order and exactly-once execution. | Compare observable effects against independent predictions, including skipped branches and early traps. Require rejection of duplicated or reordered effects wherever order is specified. |
| 4.5 | Combine indexing operations. | Exercise negative indices, slices, nested reads and assignment destinations with computed operands. Distinguish element and slice endpoints, evaluation and write order, and overlap. |
| 4.6 | Combine symbolic lengths with other rules. | Check constants, aliases, generic instances and compile-time evaluation against runtime results. Exercise changed bindings and independent specializations. |
| 4.7 | Check diagnostic and command consistency. | Verify the relevant command outcomes, original source ranges, TLS edits and recovery. Keep compiler rejection, runtime failure and unsupported verification separate. |
| 4.8 | Consolidate coverage. | Integrate reviewed cases and negative controls into release checks, rerun earlier cases, document unsupported forms and audit coverage against 4.1. |

Use targeted checks between steps. Keep search limits unchanged. Record the reason and location of any unsupported case. Promote a case only with independent evidence, including altered-output controls and applicable execution comparisons. Do not execute invalid or deliberately altered output. The panel measures bounded evidence and leaves the universal theorem open.

## Priority 5 · Review and ownership proof

**Complete.** The [assumption report](../practical/obligation-review.md)
reconciles all 626 rule obligations and the production statement. The new
Lean results derive ownership accounting from resolved body, cleanup and
caller operations. They cover all supplied target paths and replay after
modeled cache changes. The practical proof family gained 15 general
theorems and 40 controls. The independent grid matches all 7,696 rows.
The release audit checks the three new indexing premises and detects
changed duties even when names and signatures match.

The language inventory still has 437 scoped results and 189 broader open
items. One observer, 28 production proofs and independent external meanings
remain open. The next ownership step is connecting actual path extraction
to the trace inputs.

## Priority 6 · Odin reliability

**Investigation complete on macOS.** The [backend review](../practical/odin-reliability.md)
covers the retained cases, scheduling comparison, toolchain choice,
private build, permanent first-attempt checks and paired benchmarks.
The upstream fix for publishing LLVM names matches the historical failure.
The cause of the separate escape-analysis assertion remains uncertain.
Keep the narrow macOS preflight workaround and retain any new first
failure for comparison.
