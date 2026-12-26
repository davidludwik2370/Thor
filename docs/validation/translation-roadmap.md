# Thor translation verification roadmap

This historical plan records the earlier stages 9–15. Follow the
[eleven-stage completion plan](translation-completion.md) for current work
and reassess after stage 10.

[Language rules](../language-rules.md) define the obligations. [Evidence inventory](../semantics.json) links tests to definitions, theorems and replay scopes. [Model review](translation-model.md) records assumptions. The [five-step certificate roadmap](translation-certificates.md) sets the next priorities and explains how the existing proofs fit together. Keep stages 15.3 and 15.4 open as regression milestones. Reconsider stage 16 with the user after 15.

Use [verification by obligation](translation-coverage.md) to measure
language coverage. Keep application counts as regression evidence.

## Starting point and review policy

On 2026-12-14, the checked macOS ARM64 project pass verified 8 of 52 translations. The first unsupported form in the other 44 was a declaration or type in 14, an expression or switch in 10, lexical or directive syntax in 7, an import in 7, a signature in 4 and mixed Odin in 2. A later blocker can remain after the first one is removed. Track the same 30 bundled and 22 local projects. Add independent fixtures so those projects never define the semantics.

For each step, compare the Thor specification, source interpretation, real lowering and Odin interpretation. Make versioned assumptions explicit. Require separate evidence for grammar, name/type resolution, behavioral preservation and safety. A structurally accounted file alone cannot earn a translation verdict. Unsupported syntax, unknown effects, an exhausted check, a timeout and a proved mismatch must stay distinguishable. Never use a fresh output as the specification for an arbitrary rewrite.

Before closing each stage:

- Review the formal definitions against the written rules, including observations that distinguish plausible wrong definitions. Audit Lean dependencies and check the evidence inventory.
- Test real translations, deliberately incorrect transformations rejected for the intended reason, combinations outside the examples, and observable behavior in checked, assertion-disabled and unchecked native builds. Keep existing limits.
- Rerun the 52-project corpus. Record coverage, first outstanding obligations, performance, assumptions and regression results. Keep work outside regular builds unless justified by measurements.
- Note any unresolved language decision for the user. Otherwise continue to the next stage. Only check off completed, verified work.

## 9. Complete the source grammar

- [x] 9.1 UTF-8, Unicode identifiers and literals, comments, directives, byte positions and diagnostic locations.
- [x] 9.2 Constants, globals, immutable bindings and initializers.
- [x] 9.3 Fixed, enumerated and dynamic arrays, slices, pointers, maps and nested types.
- [x] 9.4 Structs, unions, enums, bit sets and composite literals.
- [x] 9.5 Procedure types, aliases, generic declarations and multiple named results.
- [x] 9.6 Expressions, precedence, arithmetic, casts and addresses.
- [x] 9.7 Mixed Thor/Odin packages and build configuration selection.

Exit when all 52 projects have complete structural accounting with unsupported semantic transformations explicitly identified.

## 10. Resolve names and types

- [x] 10.1 Lexical scopes, shadowing, forward references, package namespaces, wildcard and selective imports and using declarations.
- [x] 10.2 Alias and distinct identity, anonymous structures, generic substitution, reflection names, widths, signedness and target layouts.
- [x] 10.3 Overload candidates, specializations, named, default and variadic arguments, callbacks and dependent type defaults.
- [x] 10.4 Independently check both sides resolve the same identities. Reject a valid-looking substitution of a different overload.

Exit when every supported variable reference and call has checked declaration and type identities across translation.

## 11. Complete expression and control-flow proofs

- [x] 11.1 Immutability and parameter restrictions.
- [x] 11.2 String concatenation and repetition.
- [x] 11.3 Powers and struct arithmetic.
- [x] 11.4 Membership, intervals, extrema and conditional expressions.
- [x] 11.5 Negative indexing, slicing and sequence operations.
- [x] 11.6 Comparison cases, switch expressions and skipped branches.
- [x] 11.7 Multi-result or_else, or_panic, or_return and optional results.
- [x] 11.8 Implicit fn returns, named results and early exits.
- [x] 11.9 Typed and nested loops, labeled jumps, and defer.
- [x] 11.10 Array literals, comprehensions, sets and unpacking.

Exit when proofs compose through nesting, preserving values, effects, order, evaluation count, skipped work, traps and cleanup. Include mutation during evaluation of a saved base.

The [composition theorem and its assumptions](translation-model.md#expression-and-control-flow-composition)
apply to resolved plans. Linked replay additionally requires evidence that
the actual source and emitted Odin instantiate the rules. Some operations
currently have local checks only. Keep these separate when expanding the
reader toward the 52-project requirement in stage 15.

## 12. Ownership, allocation and memory safety

- [x] 12.1 Typed heaps, nested storage, strings, maps, sets, pointers, overlapping views, failure, relocation and invalidation.
- [x] 12.2 Scoped and explicit destruction, temporary strings, defers, partial initialization, transfers and early exits.
- [x] 12.3 Pure function scratch ownership, promotion, named allocation checks, generic and recursive calls, callbacks, nested graphs, SOA and big numbers.
- [x] 12.4 Contract enforcement and erasure, conditional transfers, borrowed returns, exclusivity, sharing and worker contracts.
- [x] 12.5 Connect fn and vet certificates with the same source operations, identities, execution paths, configuration and assumptions in the preservation proof.

Exit when an actual source safety theorem transfers to emitted Odin for the supported fragment. Record caller input validity, bounds policy and library contracts explicitly. A translation check by itself never implies memory safety.

The [stage 12 review](translation-progress.md#stage-12-final-review)
records the supported scope. The joint theorem applies to fixed buffers
with the documented input, bounds and library assumptions. The broader
ownership rules have [separate evidence](translation-model.md#ownership-evidence-and-its-limits).
The CLI does not apply them to every source program.

## 13. Compile-time execution

- [x] 13.1 Typed arithmetic, widths, conversions and intermediate results.
- [x] 13.2 Arrays, structures, enumerations and composite constants.
- [x] 13.3 Nested, generic and callback calls.
- [x] 13.4 Loops, switches and recursion.
- [x] 13.5 Allocation, mutation and cleanup.
- [x] 13.6 Arbitrary precision integers, rationals and floating-point operations.
- [x] 13.7 Reconstruct fresh owned runtime results.
- [x] 13.8 Required, optional, aggressive and override policies and barriers.
- [x] 13.9 Cache keys, dependencies, target identity, invalidation and replay.

Exit when each replacement has independently checkable evidence for evaluation, type and reconstruction. Reject incorrect or stale cached results. Consider computation certificates for expensive evaluation.

The [stage 13 review](translation-model.md#compile-time-evaluation-and-replay)
describes the supported fragments. The general project reader covers closed
scalar calls and row constructors. Typed mixed programs and large-number
data have separate whole-file proofs. The full native evaluator, arbitrary
floating-point rounding and cache dependency discovery remain outside them.

## 14. Libraries and external interfaces

- [x] 14.1 Thor helpers for normalization, scoped cleanup, scratch allocation, promotion, formatting, comprehensions and type checks.
- [x] 14.2 Thor basic, including `fmap`, `pmap`, `sorted`, reductions (`sum`, `and`, `or`), `zip`, `deepclone`, arenas, hashing and conversions.
- [x] 14.3 Versioned Odin interfaces, including fmt, mem, slice, os, strings, math and other used APIs.
- [x] 14.4 Check foreign call sites, arguments, ordering and ownership against declared interfaces, including Raylib.
- [x] 14.5 Parallel workers, partitioning, captures, failures, joining, ownership and reconstruction. State scheduling and synchronization assumptions.

Exit when all dependencies in a verified program have machine-readable checked or trusted evidence. No silent dependency assumptions.

The [stage 14 review](translation-model.md#libraries-and-external-interfaces)
covers the admitted program and linked grammars. Each replay checks ordered
interface occurrences. Trusted effects and versioned package identities
remain explicit. Foreign sites retain their obligations, including those
matching the narrow Raylib protocol. The collection and worker laws describe
the reviewed models. Proving arbitrary library bodies or OS behavior lies
outside this stage.

## 15. Whole-project composition

- [x] 15.1 Transitive and shared dependencies, generated packages, mixed Thor and Odin sources in the linked fragment.
- [x] 15.2 Consistent cross-file declaration identities, types, specializations and generated helpers for accepted translations.
- [ ] 15.3 Debug and release, assertions and bounds configurations, compile-time modes, macOS, Linux and Windows on supported ARM64 and x86-64 targets.
- [ ] 15.4 Complete translation verification of all 52 projects plus independent generated combinations. Check all active operations and file inventories.
- [x] 15.5 Reusable validated proofs, invalidation and incremental verification in one kernel session. Benchmark verifier and ordinary build overhead separately.

Exit when the complete project results are reproducible within their explicit trust boundaries. List untested configurations separately. Preserve the distinction between translation fidelity, source safety and the behavior of the native backend.

## Change and evidence log

- 2026-12-14. Started stage 9. The current project reader stops at the first unsupported semantic form. Add a structural pass with separate evidence so the grammar can be reviewed even for projects with pending semantic proofs. Preserve the existing strict project verdict.

- 2026-12-14. Reviewed stage 9. All 52 projects passed source accounting on macOS arm64 in normal mode (64 application files, 517,445 bytes, 68,043 tree nodes, 16.96 seconds). Strict replay retained 8 verified and 44 unsupported (41.96 seconds with one shared dependency build excluded). Per-project timings, first obligations and scope are in `dist/validation/translation-9/projects.md`. Fixed the frontend span of a synthesized map-comprehension return. Corrected token definitions for dereference assignment and an uninitialized declaration. Preserved right-associated powers and the inferred length marker. The 94 comprehension tests, 11 grammar tests, 7 assertion hygiene tests, Lean audit and 405 cross-checks passed. The broader translation suite continues alongside stage 10. Header selection, the host proposal parser, and the connection from actual bytes to lexeme classification remain explicit assumptions. No change to the language rules was needed.

- 2026-12-14. Stage 10 has separate name, type and dispatch checks. Tests cover
  10.1–10.4 for the supported fragment. A conditional project replay and an
  independently checked resolution are different claims. The latter remains
  pending for seven of the eight conditional replays. Carry unresolved helper
  correspondences into the relevant later stages. See [progress](translation-progress.md).

- 2026-12-14. Stages 11–14 added narrower verified increments where the exit
  criteria are still open. See the checkpoint for model-only and real-project
  distinctions. Formal composition is useful independently of full syntax
  recovery. Keep the unsupported cases as work items, especially for nested
  ownership, external effects and general compile-time evaluation.

- 2026-12-14. Stage 15 now checks root and sibling import graphs in dependency
  order, including shared imported packages, and byte-exact inherited Odin.
  Treat inactive files as an inventory obligation only after checking their
  exclusion on both sides. Cache only successful proof scripts for the
  lifetime of one set of compiled Lean dependencies. Defer persistent proof
  reuse until the dependencies and toolchain can be bound to a durable key.
- 2026-12-14. A generated stage 15 example exposed a stage 13 model omission
  in required mode. The link check now derives nested evaluation demand from
  the enclosing expression. A mandatory parent can require a folded fn child
  even when a similar optional call would execute at runtime. Ordinary proc
  calls follow their own policy. Retain negative tests for both directions.

- 2026-12-14. Stage 13 uses independent typed computation and exact
  arithmetic for the closed rules. Retain per-site type witnesses on
  scalar cache hits. A final scalar alone missed different cold and warm
  output for a nested explicit request. Defer large trace certificates
  until replay costs justify their additional checker.

## Evidence and outstanding work by step

The checkboxes above describe the original exit criteria. This table records
partial results, including models that are useful before a reader can
instantiate them from arbitrary files. The [progress log](translation-progress.md)
records test results and the [model review](translation-model.md) lists trust
assumptions. An unchecked box is an open obligation.

| Steps | Evidence so far | Limits and remaining work |
| --- | --- | --- |
| 10.1 | Two independently constructed scope tables, imports, local recursion and shadowing. | Promoted paths and recursive nominal record receivers are checked. General implicit receiver coercions remain. |
| 10.2 | Target atoms, reflected names, aliases, anonymous records, fixed and enum indices, inline capacities, bit sets, tagged unions and checked constants. | Recursive records and representation modifiers are checked for admitted types. General contextual conversions and additional ABI forms remain. |
| 10.3 | Exact and ranked integer overloads, checked generic substitutions, named/default arguments, positional callbacks and expanded-input result records. | Membership filters and scalar and expanded result_type_of defaults now check. Caller metadata is checked for direct flat calls. Broader coercion ranking and arbitrary constraints remain. |
| 10.4 | Paired name, type and call checks passed on every linked project in all four modes. | Extend both projections alongside new transformations. |
| 11.1 | Checked permission closure, immutable declarations, constrained parameters and promoted paths. Erasure composes with execution of an admitted plan. | The source reader must supply the complete graph for the supported grammar. |
| 11.2–11.4 | Ordered operands, byte repetition, modular powers, nested field traversal with padding, compound place selection, membership, intervals, extrema and lazy selection. | The product theorem assumes a resolved tree. Linked record arithmetic currently requires integer fields and flat named layouts. Storage and library behavior have separate obligations. |
| 11.5–11.6 | Captured views, signed endpoints, same-base mutation, rebinding, retirement, first match and skipped stores. | Incoming headers and place identities must be valid. Additional syntax needs its own extraction evidence. |
| 11.7–11.9 | Optional status, discarded defaults, panic, propagation, tail and named returns, lexical cleanup, typed ranges, per-visit narrowing and labeled jumps. | The caller supplies the resolved failure tuple and named-slot convention. A finite guard limit never proves termination. |
| 11.10 | Ordered literals, filtered comprehensions, exact unpacking arity and integer set membership after insertion and four set operations. | The model assumes key equality and resolved iteration behavior. Table lifetimes and foreign iterators need storage and library evidence. |
| 12.1 | Typed generation, initialized extent, permission and graph checks. Nested slices save their own base and length. Overlap, relocation and invalidation have explicit theorems. | The caller supplies live inputs and complete edges. Maps, sets, columns, pointers, bytes and limbs have storage models. Their full APIs remain outside the linked reader. |
| 12.2 | Construction failure releases just the successful prefix. Linked execution checks explicit and scoped cleanup, temporary formatting, transfers, literal branches and early void returns. | Linked allocation must succeed. The failure theorem applies separately to the resolved acquisition sequence. |
| 12.3 | Named scratch obligations, ownership transfer, tree reconstruction, concrete specializations, callback routes and induction over finite returns. Direct clone calls resolve to the exact pure function and argument extent. | Body proof required for recursion. Automatic fn extraction in this theorem is limited to the admitted clone grammar. |
| 12.4 | Checked path erasure, returned view containment, destination and guard, competing loans and worker conflicts. A separate whole-file proof checks actual erasure on unary integer-slice helpers. | The complete set of competing arguments, live loans, workers, destinations and path effects must be supplied. More complex contracts lack automatic extraction. |
| 12.5 | `ThorSafety.transfer` combines entry, checked-fn and VetReplay evidence with the same program, slots, continuations and mode on both sides. | The joint projection covers fixed-buffer entry paths. Dynamic growth, handoffs and formatted temporaries have the separate `ThorSafety.linked` theorem only. No assumption about the whole-project vet verdict. |
| 13.1–13.4 | Typed arithmetic and conversions, ordered composite reconstruction, enum selection, counted loops and decreasing recursion. Linked nested calls and a generic callback. | Extend source extraction beyond the closed grammars and certify arbitrary control flow. |
| 13.5–13.7 | Snapshot, release, independent row reconstruction, exact nonzero integer and rational backing blocks, and exact f32/f64 halving. | General alias graphs, failure paths, other arbitrary precision operations and IEEE rounding. |
| 13.8–13.9 | Nested demand, runtime barriers, four modes and equality of the checked typed cache result with a fresh derivation. Cold and warm compiler witnesses compared directly. | Prove dependency discovery, native execution and physical cache publication. |
| 14.1–14.2 | Widened bounds, loop widths, allocator selection, scratch isolation, ordered builder and formatting laws. Collection models cover map, reductions, sorted permutations, shortest zip lanes, graph topology, arenas, incremental hash input and parser status. | Concrete allocators, native sort, graph discovery, formatting, schema selection, parsing and hash algorithms remain trusted. |
| 14.3–14.4 | Kernel checks the import and trusted-group sequence on each side. Host reports identify transitive runtime sources and SDK trees. Foreign argument modes, evaluation identity and a guarded window lifecycle have separate checks. | The source reader only recognizes a straight-line Raylib protocol. Foreign implementation and ABI, toolchain selection, authoritative roots and native behavior remain external. |
| 14.5 | Unique job assignment, fallback execution, projected worker lifetimes through join and destruction, separate result storage and input-order reconstruction. Source regression checks cover the scheduling paths. | The model requires valid captures, a complete permutation of job completions, synchronization and allocator guarantees. General native code extraction is open. |
| 15.1–15.2 | The [workspace theorem](translation-model.md#whole-project-replay) relates complete file lists to linked bundles. Nested shared libraries, mixed Odin, implicit and explicit qualifiers, cross-file integer evaluation, paired resolution and helper evidence are checked for the admitted grammar. | Project-relative dependencies only. Native wrappers can be accounted for separately. New specialization and helper forms still require a derivation. |
| 15.3 | macOS and Ubuntu ARM64 checked all 52 projects in five emission profiles and four compile-time modes separately. 310 native runs on the two systems, plus 93 additional Mac mode checks and 90 Rosetta runs. | Native x86-64 and Windows, and untested combinations of modes and profiles. Emulation and cross-emission remain separate evidence. |
| 15.4 | Graph and interval coverage for all 52. 17 linked proofs on macOS ARM64. Separate copy checks cover 34 bare returns across ten projects. The previous Ubuntu ARM64 run verified 15. Generated combinations and deliberately changed artifacts retain independent checks. | Clear the 35 first obligations in the [corpus report](translation-corpus.json), then recheck each next obligation. |
| 15.5 | Bounded exact-script and closed resolution goal reuse within one session. Fresh extraction, dependency edits, failed batches and invalidation tests. | No persistent cache. Sharing between sessions would require binding the full toolchain and proof dependencies. |

- 2026-12-14. Promoted reads now carry the declaration route on both sides. Pointer writes through promoted fields reach the original permission root. Recursive generic records use the same argument identities at the back edge. Growing instantiations are still unsupported. Next couple the clause on a generic overload to its applicability proof before comparing winners.

- 2026-12-14. Added a second fixed-buffer projection, computed from the linked entry itself, including an exact-length pure clone. Kept the general resolved contracts and the narrow erasure fixture separate from the CLI. See [ownership evidence and limits](translation-model.md#ownership-evidence-and-its-limits).

## Next implementation order

1. Keep the paired resolution and nested preservation proofs mandatory for
   the operations they cover. Check new source forms and their generated
   helpers together, including shadowed declarations and field projections.
2. Preserve the separate ownership and source safety checks from stage 12.
   Use the stage 13 phase judgments and stage 14 interface ledger when
   adding new operations. Keep unresolved assumptions visible.
3. In stage 15, recheck each outstanding project obligation after every
   extension. Repeat the matrix on the selected targets before drawing
   cross-platform conclusions. Matching tokens alone cannot establish
   the behavior of an unmodeled operation.
4. Revisit stage 16 only after reviewing the remaining gaps with the user.

- 2026-12-14. Stage 10 exit applies to the checked grammar. Preserve explicit
  obligations for unknown overload rankings, native ABI layouts and other
  signatures as each new operation enters the reader. A successful build
  cannot establish that the emitted program preserves behavior.

- 2026-12-14. Stage 11 review completed for the modeled expression and
  control-flow rules. The induction covers nested plans, including writes
  during saved-view evaluation. Product traversal and compound updates
  preserve typed projections and skip padding. A prior model incorrectly
  truncated unequal record operands. Both semantics now reject them.
  The [checkpoint](translation-progress.md#stage-11-final-review) records
  221 passing tests and both full matrix runs. The [corpus](translation-corpus.json)
  has 13 linked translations with checked resolution and 39 unsupported
  projects in every mode. General syntax recovery, storage, libraries and
  cross-platform verification remain separate obligations. No change to
  search limits or language design was required.

- 2026-12-14. Stage 14 review completed for modeled interfaces on macOS
  ARM64. The roadmap now uses the exported `fmap` name and actual reduction
  helpers. Zip views stop at the shortest column. Classifier programs,
  generated support and direct application dependencies have explicit
  evidence. [Stage 14 results](translation-progress.md#stage-14-final-review)
  record all four modes, including repeated checks.

- 2026-12-14. [Stage 15 local review](translation-progress.md#stage-15-local-review)
  added a correspondence between linked units and file inventories, proofs
  for local import graphs and emitted byte ranges, qualified arithmetic
  replay across providers, and incremental reuse of closed resolution
  checks. The graph and interval results stay separate from translation
  verdicts. The reusable cache is deliberately session-local. Next work
  remains under 15.3 and 15.4. Start with source extraction for typed
  constants and compound expressions and keep first unsupported locations
  visible. Do not count local target emission as native execution.

- 2026-12-14. [Further local validation](translation-progress.md#stage-15-local-continuation)
  found a platform-dependent SDK helper in `publish`. The reviewed Linux
  helper is pinned independently. Typed table extraction advanced three
  further projects. The comparison tool checks repeatability and reports
  cross-host differences without treating an unsupported pair as proof.

- 2026-12-15. [Named value results](translation-progress.md#stage-15-named-value-results)
  extended body replay to fixed aggregates, signed indices and conditional
  selection. Track return copies inside unsupported applications separately.
  Logical copies of fixed-capacity buffers cover only their live elements.
  Next distinguish local bindings from shadowed results, then handle
  ownership and scheduling of scoped parallel outputs. Do not grant a
  trusted primitive to an entire parallel call without these obligations.
