# Typed extensions

[Core 4](translation-core.md) answers a question about **resolved operations**.
Given the same inputs, what must the translator select, what may it erase,
and does the resulting Odin operation preserve the behavior of the Thor
operation in a larger program?

For example, consider a generic word callback selected inside a protected
region. The translator must validate the substitutions, select one declaration,
evaluate its argument once, restore the caller and release the still-owned
storage. Changing the target can change the result. Removing the release
can leave the observed return value unchanged. The proof compares the call
and cleanup events as well as the result and heap.

## Claim and scope

[ThorExtension.lean](../../proofs/ThorExtension.lean) instantiates the
[Core 1 contract](translation-boundary.md) with a mixed unit. Its input is
either an already native instruction tree or a resolved extension tree.
The public interface, effective configuration, caller, allocator and
external responses have the [Core 2](translation-typed.md) and
[Core 3](translation-flow.md) meanings. The model contains no Rust syntax,
printer, file loader, cache, or executable.

- `expand` defines source meaning by expanding extension rules into Thor
  statements. `emit` constructs target instructions directly. The two
  functions share primitive contracts including the word representation,
  candidate eligibility and static gates.
- `bridge` proves that direct emission equals compiling the expansion,
  including rejection. It covers every constructor by induction. The
  target must reverse the body and post positions of a loop and put the
  defer handler after the protected code. A missing branch or a failed
  operand cannot yield a partially built unit.
- `joins` identifies the emitted subtree and relates the mapped machine
  cursors at every step. `correct` gives a target on every accepted input,
  with the same interface and a permitted complete observation on each
  call, including divergence. Native instructions pass through unchanged
  only after validation.
- `coverage` proves in both directions that the builder produces an image
  exactly when the source is accepted. `rejected` and `exactDiagnostics`
  additionally cover mandatory static gates. Every failed active gate
  appears at its supplied site with its category, and every such report
  corresponds to a failed gate. The claim excludes wording, diagnostic
  priority, syntax errors and other failures such as ambiguous dispatch.

The quantifiers include arbitrary finite nesting of the listed constructors
and unbounded loop execution. They allow arbitrary resolved Core 3 bodies
and continuations in their declared positions. They do not establish that
a frontend produces these inputs, that the static analysis summaries
correspond to a particular body, or that the production compiler emits
these instructions. Preserving an invalid-access observation is separate
from establishing memory safety.

## Which rule runs

[Selection](../../proofs/ThorExtensionSelect.lean) makes the following distinctions.

- **Calls.** A table supplies unique specialization keys and complete
  candidate signatures. Every instance, including each losing candidate,
  must pass substitution and constraint checks. Only closed, nonvariadic
  calls with one supplied word argument and a word result are represented.
  The source filters for one viable declaration. The target counts viable
  candidates and looks up the first. `unique` requires exactly one before
  checking its result type. An explicit callback must use its full key.
  Only omission selects a fallback. The selected body is a resolved Core 3
  statement. Dynamic choices can branch between such calls. Nil callbacks,
  escaping closures, ranked conversions, recursive call graphs and arbitrary
  argument packs require other proofs.
- **Phase.** A resolved request includes eligibility, demand, mode, debug
  setting and barrier. `policyExact` compares a demand-first specification
  with the mode-first selector across every request. A natural literal or
  selection becomes a literal, residual expression or refusal. A captured
  scalar helper can also produce a runtime trap. A selected compile-time
  trap rejects the unit without retry, even for an optional fold. Word
  results must fit. `whenEq` discards the inactive
  alternative before checking it. A runtime branch, even one with a literal
  condition, checks both arms. The host executable, effects, reconstruction
  and cache reuse retain their separate obligations.
- **Checks.** The reader supplies complete effect paths, ownership and
  worker obligations, binding uses, writes, index domains, types and
  possible call edges. `decision` relates checks to their individual
  judgments. For a normalized pure function the gate is the existing
  conservative body check. `checkedBody` gives the caller safety theorem on
  success. A refusal can reflect an incomplete proof. Successful gates add
  no runtime operations. No gate certifies that the reader found every
  relevant event.
- **Exits.** A tail expression returns a snapshot. A fallback selects one
  continuation after a single Boolean status. A list can use simultaneous
  assignments to already resolved places. `orPanic` terminates at the
  original site even with assertions disabled. Modeling that failure as
  an assertion would let execution continue. As in Core 3, a panic skips
  pending normal-exit handlers.

## Materialized data and workers

[Data operations](../../proofs/ThorExtensionData.lean) consume ordered,
already captured operands. Their evaluations, shapes, callback purity and
representation choices must be established before this interface. A helper
produces data, a mandatory trap or a refused shape. `scalarResult` requires a
single word. `withOwner` explicitly materializes a logical word buffer for
the continuation. A transferred binding is cleared, a still-bound owner is
released on normal unwind, and refused allocation does not install the
handler. This is a choice of storage in the model. It does not assign a
heap allocation to every array literal or scalar helper.

`helper` compares each target operation with its value specification.
A field already carries its own width and signedness. `fieldValues`
preserves it exactly. For example, the unsigned 64-bit result of adding
one to 9,223,372,036,854,775,807 is positive. It cannot pass the signed
word interface, so this projection refuses it. Only raw power and
word-record bit patterns receive signed word decoding.

The default word sort uses a common merge sort with separate order and
permutation proofs. The byte fold has a separate chunking theorem.
Map and filter use pure identity, negation or affine functions on words.
For parallel mapping, `complete` proves the ordered result including
zero jobs, worker-count limits and serial fallback. `schedules` establishes
existence of a complete run and covers **every** complete interleaving of
the modeled lanes, including local execution after task launch failure.
Each index occurs once, retains its output position and respects its lane
history. Scheduling itself is hidden at the caller boundary. Fairness,
native threading, races in arbitrary effects and OS failures outside the
pool contract are excluded.

## Reading the coverage

Run `python3 tools/check_semantics.py --rule fn-callback` for a rule, or
use `--json` for the full cross-reference. Each case in `extensions.cases`
gives its intent, layer, any overriding restriction and all associated rule
projections with the original obligation IDs. Follow each rule's
`extensions` field for the operation, proof names and restriction. A
spelling, renderer site or library entry does not automatically qualify for
the operation. First check the exact case and the projection's preconditions.

- **typed** identifies a projection into the combined model.
- **gate** identifies a static judgment or a diagnostic for one.
- **fragment** identifies a separate result outside that composition.
- **input**, **delivery** and **companion** identify responsibilities before,
  after or outside the modeled translation.

These labels supplement the original [boundary roles](translation-boundary.md).
A rule can have a typed projection even if other parts remain input assumptions.
The [review tool](../../tools/translation_extensions.py) checks each rule
once, every case link, exact obligation ownership and public proof references.
The [open obligations](translation-coverage.md) keep their original status.

[Regression tests](../../tests/test_translation_extensions.py) exercise mixed
trees, incorrect targets and independent Python expectations for 192 phase
requests and 640 pool configurations. Run the focused and kernel checks with

```sh
python3 tools/check_semantics.py
python3 tools/check_vet_proof.py
python3 tools/test_compiler.py --match '^tests\.test_translation_extensions\.'
```

<!-- Core 4 operation inventory -->

## Operation inventory

94 rules, 333 cases, 618 rule-to-case links.
The links describe where to check a rule. They confer no additional production proof credit.

| Rule | Scope | Operation | Reviewed results | Limit |
| --- | --- | --- | --- | --- |
| [`program-selection`](../language-rules.md#program-selection) | input | resolved interface, keys and slots | — | Assume complete selection, provenance, names and promoted field resolution. |
| [`program-odin`](../language-rules.md#program-odin) | typed | Region.native | [`ThorExtension.correct`](../../proofs/ThorExtension.lean#L184) | Identity on admissible Odin instructions, not arbitrary Odin text or ABI extensions. |
| [`program-migration`](../language-rules.md#program-migration) | companion | migration and advice | — | Independent command or advice rules. No runtime operation or static exemption. |
| [`names-scope`](../language-rules.md#names-scope) | input | resolved interface, keys and slots | — | Assume complete selection, provenance, names and promoted field resolution. |
| [`names-import`](../language-rules.md#names-import) | input | resolved interface, keys and slots | — | Assume complete selection, provenance, names and promoted field resolution. |
| [`names-using`](../language-rules.md#names-using) | input | resolved interface, keys and slots | — | Assume complete selection, provenance, names and promoted field resolution. |
| [`names-location`](../language-rules.md#names-location) | typed | Site and Key | [`ThorTyped.execution`](../../proofs/ThorTypedBridge.lean#L109) | Preserve supplied file and byte spans on events and stops. Caller text, columns and paths come from the reader. |
| [`eval-order`](../language-rules.md#eval-order) | typed | Flow.assign and set | [`ThorTyped.Batch.once`](../../proofs/ThorTypedBatch.lean#L32), [`ThorTyped.Batch.visible`](../../proofs/ThorTypedBatch.lean#L122) | Word stores, captured places, left-to-right effects and overlapping writes. No arbitrary aggregate destructuring. |
| [`eval-choice`](../language-rules.md#eval-choice) | typed | choose and branch | [`ThorTyped.execution`](../../proofs/ThorTypedBridge.lean#L109), [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103) | Typed guards and one chosen arm, including an early exit. |
| [`eval-exit`](../language-rules.md#eval-exit) | typed | jump, loop and returnVal | [`ThorTyped.Flow.everyJoin`](../../proofs/ThorTypedPaths.lean#L68), [`ThorTyped.Flow.divergence`](../../proofs/ThorTypedPaths.lean#L85) | Labeled transfers and one scalar result or unit per call. |
| [`eval-defer`](../language-rules.md#eval-defer) | typed | deferAt and protect | [`ThorTyped.Flow.unwind`](../../proofs/ThorTypedSimulation.lean#L24) | Nested confined cleanups, with a snapshot before unwinding. |
| [`eval-trap`](../language-rules.md#eval-trap) | typed | check and panicAt | [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103), [`ThorTyped.execution`](../../proofs/ThorTypedBridge.lean#L109) | Bounds, elidable assertions and unconditional stops. No process or message formatting model. |
| [`storage-generation`](../language-rules.md#storage-generation) | typed | create and append | [`ThorTyped.Storage.growth`](../../proofs/ThorTypedStorage.lean#L154), [`ThorTyped.Storage.noPartialGrowth`](../../proofs/ThorTypedStorage.lean#L213) | Logical word buffers and a common allocation policy. Physical allocator implementation is external. |
| [`storage-access`](../language-rules.md#storage-access) | typed | borrow and pin | [`ThorTyped.Storage.same`](../../proofs/ThorTypedStorage.lean#L170), [`ThorTyped.Flow.checked`](../../proofs/ThorTypedPrograms.lean#L144) | View identity, bounds and writable permission. Transitive permission inference precedes this model. |
| [`storage-clean`](../language-rules.md#storage-clean) | typed | withOwner, give and release | [`ThorExtension.joins`](../../proofs/ThorExtension.lean#L133), [`ThorTyped.Storage.taken`](../../proofs/ThorTypedStorage.lean#L200) | One logical slot per binding, conditional release on unwind and explicit whole-owner moves. |
| [`binding-immutable`](../language-rules.md#binding-immutable) | gate | immutable and unused | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorExtension.rejected`](../../proofs/ThorExtension.lean#L262) | Resolved write or qualifying-use lists, including specialization identity. Completeness of those lists is assumed. |
| [`binding-slice`](../language-rules.md#binding-slice) | typed | borrow and pin | [`ThorTyped.Storage.same`](../../proofs/ThorTypedStorage.lean#L170), [`ThorTyped.Flow.checked`](../../proofs/ThorTypedPrograms.lean#L144) | View identity, bounds and writable permission. Transitive permission inference precedes this model. |
| [`expr-array`](../language-rules.md#expr-array) | typed | operate on array, concat and repeatBytes | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorExpr.sameOp`](../../proofs/ThorExpr.lean#L177) | Captured ordered word lists and natural repetition counts. Shape and element types are resolved. |
| [`expr-membership`](../language-rules.md#expr-membership) | typed | operate on member and extreme | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorExpr.empty_spread`](../../proofs/ThorExpr.lean#L172) | Integer equality and extrema, including the empty spread status. |
| [`expr-interval`](../language-rules.md#expr-interval) | typed | interval | [`ThorTyped.ranges`](../../proofs/ThorTypedBridge.lean#L50), [`ThorTyped.execution`](../../proofs/ThorTypedBridge.lean#L109) | Signed word comparisons with resolved open or closed endpoints and inversion. |
| [`expr-constraint`](../language-rules.md#expr-constraint) | gate | oneOf and Instance.valid | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorDispatch.determined`](../../proofs/ThorDispatch.lean#L254) | Canonical closed types. Constant expressions and value-list inference are outside the gate. |
| [`expr-ternary`](../language-rules.md#expr-ternary) | typed | choose and branch | [`ThorTyped.execution`](../../proofs/ThorTypedBridge.lean#L109), [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103) | Typed guards and one chosen arm, including an early exit. |
| [`expr-repeat`](../language-rules.md#expr-repeat) | typed | operate on array, concat and repeatBytes | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorExpr.sameOp`](../../proofs/ThorExpr.lean#L177) | Captured ordered word lists and natural repetition counts. Shape and element types are resolved. |
| [`expr-concat`](../language-rules.md#expr-concat) | typed | operate on array, concat and repeatBytes | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorExpr.sameOp`](../../proofs/ThorExpr.lean#L177) | Captured ordered word lists and natural repetition counts. Shape and element types are resolved. |
| [`expr-power`](../language-rules.md#expr-power) | typed | operate on pow | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorExpr.power`](../../proofs/ThorExpr.lean#L40) | Captured word base, integral exponent and a trap on negative powers. |
| [`expr-struct`](../language-rules.md#expr-struct) | typed | fields or operate on record | [`ThorExtension.fieldValues`](../../proofs/ThorExtensionData.lean#L203), [`ThorFields.fields`](../../proofs/ThorFields.lean#L33) | Flat non-padding integer fields with supplied field layouts. |
| [`loop-typed`](../language-rules.md#loop-typed) | gate | loopIndex and loop | [`ThorHelpers.loop_type`](../../proofs/ThorHelpers.lean#L25), [`ThorTyped.Flow.mapLoop`](../../proofs/ThorTypedSimulation.lean#L64) | Nonnegative fixed index domain before narrowing. Separate visited-index proof for dynamic iteration. |
| [`index-sequence`](../language-rules.md#index-sequence) | typed | fixed, index and slice | [`ThorTyped.indexOp`](../../proofs/ThorTypedBridge.lean#L65), [`ThorTyped.sectionOp`](../../proofs/ThorTypedBridge.lean#L83) | Core 2 word places and subviews with the effective indexing policy. |
| [`index-view`](../language-rules.md#index-view) | typed | fixed, index and slice | [`ThorTyped.indexOp`](../../proofs/ThorTypedBridge.lean#L65), [`ThorTyped.sectionOp`](../../proofs/ThorTypedBridge.lean#L83) | Core 2 word places and subviews with the effective indexing policy. |
| [`format-fields`](../language-rules.md#format-fields) | typed | format and withOwner | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorHelpers.format`](../../proofs/ThorHelpers.lean#L78), [`ThorTyped.Flow.unwind`](../../proofs/ThorTypedSimulation.lean#L24) | Byte chunks in capture order and scoped release. Verbs, rendering and native builder capacity are separate. |
| [`format-life`](../language-rules.md#format-life) | typed | format and withOwner | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorHelpers.format`](../../proofs/ThorHelpers.lean#L78), [`ThorTyped.Flow.unwind`](../../proofs/ThorTypedSimulation.lean#L24) | Byte chunks in capture order and scoped release. Verbs, rendering and native builder capacity are separate. |
| [`format-helpers`](../language-rules.md#format-helpers) | typed | format and withOwner | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorHelpers.format`](../../proofs/ThorHelpers.lean#L78), [`ThorTyped.Flow.unwind`](../../proofs/ThorTypedSimulation.lean#L24) | Byte chunks in capture order and scoped release. Verbs, rendering and native builder capacity are separate. |
| [`collection-build`](../language-rules.md#collection-build) | typed | select and transform | [`ThorExtension.filter_order`](../../proofs/ThorExtensionData.lean#L153), [`ThorCollections.map_order`](../../proofs/ThorCollections.lean#L9) | Word map, affine callback and half-open predicate. Captured input, no effectful predicate or deep copy. |
| [`collection-set`](../language-rules.md#collection-set) | typed | contains | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorSets.set_operation`](../../proofs/ThorSets.lean#L45) | Integer set membership after construction and algebra. No table layout or iteration order. |
| [`switch-result`](../language-rules.md#switch-result) | typed | selection, branch and skip | [`ThorTyped.switches`](../../proofs/ThorTypedBridge.lean#L56), [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103) | First matching word alternative and fallback, branch to a no-op for a skipped store. Exhaustiveness is resolved. |
| [`switch-skip`](../language-rules.md#switch-skip) | typed | selection, branch and skip | [`ThorTyped.switches`](../../proofs/ThorTypedBridge.lean#L56), [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103) | First matching word alternative and fallback, branch to a no-op for a skipped store. Exhaustiveness is resolved. |
| [`switch-compare`](../language-rules.md#switch-compare) | typed | selection, branch and skip | [`ThorTyped.switches`](../../proofs/ThorTypedBridge.lean#L56), [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103) | First matching word alternative and fallback, branch to a no-op for a skipped store. Exhaustiveness is resolved. |
| [`optional-panic`](../language-rules.md#optional-panic) | typed | orPanic | [`ThorExtension.bridge`](../../proofs/ThorExtension.lean#L94), [`ThorTyped.Flow.step`](../../proofs/ThorTypedSimulation.lean#L103) | One Boolean status and a mandatory panic at its site. No rich error payload or host exception. |
| [`optional-list`](../language-rules.md#optional-list) | typed | fallback with assign or tail | [`ThorExtension.bridge`](../../proofs/ThorExtension.lean#L94), [`ThorTyped.Flow.unwind`](../../proofs/ThorTypedSimulation.lean#L24) | One resolved success condition, lazy result stores and a single early return. Tuple ABI is external. |
| [`optional-return`](../language-rules.md#optional-return) | typed | fallback with assign or tail | [`ThorExtension.bridge`](../../proofs/ThorExtension.lean#L94), [`ThorTyped.Flow.unwind`](../../proofs/ThorTypedSimulation.lean#L24) | One resolved success condition, lazy result stores and a single early return. Tuple ABI is external. |
| [`expr-extrema`](../language-rules.md#expr-extrema) | typed | operate on member and extreme | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorExpr.empty_spread`](../../proofs/ThorExpr.lean#L172) | Integer equality and extrema, including the empty spread status. |
| [`call-default`](../language-rules.md#call-default) | typed | dispatch and invoke | [`ThorExtension.unique`](../../proofs/ThorExtensionSelect.lean#L120), [`ThorExtension.callback`](../../proofs/ThorExtensionSelect.lean#L133), [`ThorDispatch.determined`](../../proofs/ThorDispatch.lean#L254) | Closed unary word specializations, unique viable candidate and optional default callback. No recursive inference. |
| [`call-type`](../language-rules.md#call-type) | typed | dispatch and invoke | [`ThorExtension.unique`](../../proofs/ThorExtensionSelect.lean#L120), [`ThorExtension.callback`](../../proofs/ThorExtensionSelect.lean#L133), [`ThorDispatch.determined`](../../proofs/ThorDispatch.lean#L254) | Closed unary word specializations, unique viable candidate and optional default callback. No recursive inference. |
| [`call-query`](../language-rules.md#call-query) | fragment | type-only witness and result packing | [`ThorDispatch.query_exact`](../../proofs/ThorDispatch.lean#L290), [`ThorDispatch.packed`](../../proofs/ThorDispatch.lean#L231) | Separately resolved signatures. Runtime invocation does not recompute a type query. |
| [`call-site`](../language-rules.md#call-site) | typed | Site and Key | [`ThorTyped.execution`](../../proofs/ThorTypedBridge.lean#L109) | Preserve supplied file and byte spans on events and stops. Caller text, columns and paths come from the reader. |
| [`fn-input`](../language-rules.md#fn-input) | gate | checkedFn and explicit storage | [`ThorExtension.checkedBody`](../../proofs/ThorExtensionSelect.lean#L51), [`VetFn.safe_for_all_callers`](../../proofs/VetFn.lean#L203) | Normalized branch, projection and owner paths. The model does not derive effects or name obligations from the body. |
| [`fn-result`](../language-rules.md#fn-result) | gate | checkedFn and explicit storage | [`ThorExtension.checkedBody`](../../proofs/ThorExtensionSelect.lean#L51), [`VetFn.safe_for_all_callers`](../../proofs/VetFn.lean#L203) | Normalized branch, projection and owner paths. The model does not derive effects or name obligations from the body. |
| [`fn-named`](../language-rules.md#fn-named) | gate | checkedFn and explicit storage | [`ThorExtension.checkedBody`](../../proofs/ThorExtensionSelect.lean#L51), [`VetFn.safe_for_all_callers`](../../proofs/VetFn.lean#L203) | Normalized branch, projection and owner paths. The model does not derive effects or name obligations from the body. |
| [`fn-tail`](../language-rules.md#fn-tail) | typed | tail and snapshot | [`ThorTyped.Flow.coverage`](../../proofs/ThorTypedPrograms.lean#L140), [`ThorExtension.coverage`](../../proofs/ThorExtension.lean#L175) | One typed value or abrupt termination. Structural checks can reject a path that never falls through. |
| [`fn-callback`](../language-rules.md#fn-callback) | typed | callback with resolved key | [`ThorExtension.callback`](../../proofs/ThorExtensionSelect.lean#L133), [`ThorExtension.unique`](../../proofs/ThorExtensionSelect.lean#L120) | Known non-null unary word target or omitted argument with fallback. Purity is a separate judgment. |
| [`fn-specialize`](../language-rules.md#fn-specialize) | typed | dispatch and invoke | [`ThorExtension.unique`](../../proofs/ThorExtensionSelect.lean#L120), [`ThorExtension.callback`](../../proofs/ThorExtensionSelect.lean#L133), [`ThorDispatch.determined`](../../proofs/ThorDispatch.lean#L254) | Closed unary word specializations, unique viable candidate and optional default callback. No recursive inference. |
| [`phase-run`](../language-rules.md#phase-run) | typed | compute and stage | [`ThorExtension.policyExact`](../../proofs/ThorExtensionSelect.lean#L161), [`ThorExtension.staged`](../../proofs/ThorExtensionSelect.lean#L177), [`ThorExtension.noRetry`](../../proofs/ThorExtension.lean#L122) | Closed natural selection or captured scalar helper in all four modes. No retry after a selected trap. Host execution is separate. |
| [`phase-policy`](../language-rules.md#phase-policy) | typed | compute and stage | [`ThorExtension.policyExact`](../../proofs/ThorExtensionSelect.lean#L161), [`ThorExtension.staged`](../../proofs/ThorExtensionSelect.lean#L177), [`ThorExtension.noRetry`](../../proofs/ThorExtension.lean#L122) | Closed natural selection or captured scalar helper in all four modes. No retry after a selected trap. Host execution is separate. |
| [`phase-switch`](../language-rules.md#phase-switch) | typed | whenEq | [`ThorExtension.bridge`](../../proofs/ThorExtension.lean#L94), [`ThorExtension.exactDiagnostics`](../../proofs/ThorExtension.lean#L258) | Resolved natural equality, including suppression of inactive static checks. |
| [`phase-cache`](../language-rules.md#phase-cache) | delivery | build history, resources and evidence | — | Outside the typed computation. Separate cache, resource, SDK and certificate obligations apply. |
| [`scope-owner`](../language-rules.md#scope-owner) | typed | withOwner, give and release | [`ThorExtension.joins`](../../proofs/ThorExtension.lean#L133), [`ThorTyped.Storage.taken`](../../proofs/ThorTypedStorage.lean#L200) | One logical slot per binding, conditional release on unwind and explicit whole-owner moves. |
| [`contract-check`](../language-rules.md#contract-check) | gate | contract on resolved paths | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.at_call`](../../proofs/ThorStatic.lean#L194) | Complete finite paths, declared modes, guards and caller frame supplied by the reader. |
| [`contract-read`](../language-rules.md#contract-read) | gate | contract on resolved paths | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.at_call`](../../proofs/ThorStatic.lean#L194) | Complete finite paths, declared modes, guards and caller frame supplied by the reader. |
| [`contract-write`](../language-rules.md#contract-write) | gate | contract on resolved paths | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.at_call`](../../proofs/ThorStatic.lean#L194) | Complete finite paths, declared modes, guards and caller frame supplied by the reader. |
| [`contract-exclusive`](../language-rules.md#contract-exclusive) | gate | contract on resolved paths | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.at_call`](../../proofs/ThorStatic.lean#L194) | Complete finite paths, declared modes, guards and caller frame supplied by the reader. |
| [`contract-consume`](../language-rules.md#contract-consume) | gate | contract on transfer paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.preserved`](../../proofs/ThorStatic.lean#L211), [`ThorStatic.drained`](../../proofs/ThorStatic.lean#L74) | Normalized handoff, guarded disposition and distinct drain slots. No inference of arbitrary container invariants. |
| [`contract-take`](../language-rules.md#contract-take) | gate | contract on transfer paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.preserved`](../../proofs/ThorStatic.lean#L211), [`ThorStatic.drained`](../../proofs/ThorStatic.lean#L74) | Normalized handoff, guarded disposition and distinct drain slots. No inference of arbitrary container invariants. |
| [`contract-owns`](../language-rules.md#contract-owns) | gate | contract on transfer paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.preserved`](../../proofs/ThorStatic.lean#L211), [`ThorStatic.drained`](../../proofs/ThorStatic.lean#L74) | Normalized handoff, guarded disposition and distinct drain slots. No inference of arbitrary container invariants. |
| [`contract-drain`](../language-rules.md#contract-drain) | gate | contract on transfer paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.preserved`](../../proofs/ThorStatic.lean#L211), [`ThorStatic.drained`](../../proofs/ThorStatic.lean#L74) | Normalized handoff, guarded disposition and distinct drain slots. No inference of arbitrary container invariants. |
| [`contract-return-view`](../language-rules.md#contract-return-view) | gate | contract on result paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.at_call`](../../proofs/ThorStatic.lean#L194) | Resolved owner and view origins on enumerated exits. |
| [`contract-return-owned`](../language-rules.md#contract-return-owned) | gate | contract on result paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.at_call`](../../proofs/ThorStatic.lean#L194) | Resolved owner and view origins on enumerated exits. |
| [`contract-guard`](../language-rules.md#contract-guard) | gate | contract on transfer paths | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorStatic.preserved`](../../proofs/ThorStatic.lean#L211), [`ThorStatic.drained`](../../proofs/ThorStatic.lean#L74) | Normalized handoff, guarded disposition and distinct drain slots. No inference of arbitrary container invariants. |
| [`contract-worker`](../language-rules.md#contract-worker) | gate | contract on tasks and tickets | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorChecks.closed`](../../proofs/ThorChecks.lean#L156) | Resolved task and shared-ticket events, not general concurrent execution. |
| [`contract-shared`](../language-rules.md#contract-shared) | gate | contract on tasks and tickets | [`ThorStatic.decision`](../../proofs/ThorStatic.lean#L175), [`ThorChecks.closed`](../../proofs/ThorChecks.lean#L156) | Resolved task and shared-ticket events, not general concurrent execution. |
| [`number-big`](../language-rules.md#number-big) | typed | exact and scalarResult | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorNumeric.folded`](../../proofs/ThorNumeric.lean#L44) | Closed exact natural computations projected to a representable result. No general bignum runtime or floating conversion. |
| [`attr-no-alloc`](../language-rules.md#attr-no-alloc) | gate | noAlloc | [`ThorChecks.allocation_free`](../../proofs/ThorChecks.lean#L80), [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47) | Closed may-execute graph under the effective assertion policy. Required calls cannot be elided. |
| [`attr-unused`](../language-rules.md#attr-unused) | gate | immutable and unused | [`ThorExtension.decision`](../../proofs/ThorExtensionSelect.lean#L47), [`ThorExtension.rejected`](../../proofs/ThorExtension.lean#L262) | Resolved write or qualifying-use lists, including specialization identity. Completeness of those lists is assumed. |
| [`attr-ignore`](../language-rules.md#attr-ignore) | companion | migration and advice | — | Independent command or advice rules. No runtime operation or static exemption. |
| [`vet-verdict`](../language-rules.md#vet-verdict) | companion | migration and advice | — | Independent command or advice rules. No runtime operation or static exemption. |
| [`vet-edit`](../language-rules.md#vet-edit) | companion | migration and advice | — | Independent command or advice rules. No runtime operation or static exemption. |
| [`tool-errors`](../language-rules.md#tool-errors) | gate | diagnose | [`ThorExtension.exactDiagnostics`](../../proofs/ThorExtension.lean#L258), [`ThorExtension.rejected`](../../proofs/ThorExtension.lean#L262) | Category and original site of active gates only. No wording, editor transport or diagnostic for every rejection. |
| [`basic-import`](../language-rules.md#basic-import) | fragment | helper qualification | [`ThorLibrary.unique`](../../proofs/ThorLibrary.lean#L104), [`ThorLibrary.resolved_call`](../../proofs/ThorLibrary.lean#L204) | A resolved import list and supported call pieces. No inference of the full library namespace. |
| [`basic-map`](../language-rules.md#basic-map) | typed | select and transform | [`ThorExtension.filter_order`](../../proofs/ThorExtensionData.lean#L153), [`ThorCollections.map_order`](../../proofs/ThorCollections.lean#L9) | Word map, affine callback and half-open predicate. Captured input, no effectful predicate or deep copy. |
| [`basic-pmap`](../language-rules.md#basic-pmap) | typed | parallel | [`ThorExtension.complete`](../../proofs/ThorExtensionData.lean#L92), [`ThorExtension.schedules`](../../proofs/ThorExtensionData.lean#L75) | Pure word rows. All complete modeled schedules, task failure, serial fallback and output order. |
| [`basic-sort`](../language-rules.md#basic-sort) | typed | sorted | [`ThorExtension.ordered`](../../proofs/ThorExtensionData.lean#L123) | Default ascending integer copy, permutation and pairwise order. No custom comparator or stability premise. |
| [`basic-arena`](../language-rules.md#basic-arena) | fragment | destroy | [`ThorCollections.scoped_arena`](../../proofs/ThorCollections.lean#L95) | Membership of surviving arena entries, outside the word heap. |
| [`basic-clone`](../language-rules.md#basic-clone) | fragment | cloned | [`ThorCollections.topology`](../../proofs/ThorCollections.lean#L77), [`ThorCollections.alias`](../../proofs/ThorCollections.lean#L89) | Sharing and finite paths through a relocated graph. Fresh storage and destruction require a separate argument. |
| [`basic-hash`](../language-rules.md#basic-hash) | fragment | digest | [`ThorExtension.hashed`](../../proofs/ThorExtensionData.lean#L139) | Chunking of the FNV-1a byte fold. Input schema, cycles and XXH are external. |
| [`basic-zip`](../language-rules.md#basic-zip) | typed | zipCount | [`ThorExtension.helper`](../../proofs/ThorExtensionData.lean#L209), [`ThorCollections.zip`](../../proofs/ThorCollections.lean#L47) | Length and indexed observation of two columns. Native view construction and lifetime remain separate. |
| [`basic-reduce`](../language-rules.md#basic-reduce) | typed | reduce | [`ThorExtension.reduced`](../../proofs/ThorExtensionData.lean#L161), [`ThorCollections.short`](../../proofs/ThorCollections.lean#L27) | Left reduction with word addition. Other helpers have separate contracts. |
| [`emit-readonly`](../language-rules.md#emit-readonly) | fragment | promotion | [`ThorOrigins.promotion`](../../proofs/ThorOrigins.lean#L111) | Promotion eligibility in the origin model. No change to ordinary views. |
| [`emit-resources`](../language-rules.md#emit-resources) | delivery | build history, resources and evidence | — | Outside the typed computation. Separate cache, resource, SDK and certificate obligations apply. |
| [`emit-private`](../language-rules.md#emit-private) | typed | Key and call frame | [`ThorTyped.Flow.mapEntry`](../../proofs/ThorTypedSimulation.lean#L81), [`ThorTyped.Flow.mapReturn`](../../proofs/ThorTypedSimulation.lean#L50) | Preserve resolved declaration identity and restore caller bindings. Fresh names are supplied. |
| [`emit-conversion`](../language-rules.md#emit-conversion) | fragment | numeric conversion | [`ThorValues.conversion`](../../proofs/ThorValues.lean#L64) | Resolved numeric witnesses only, outside the word-only invocation. |
| [`emit-assignment`](../language-rules.md#emit-assignment) | typed | Flow.assign and set | [`ThorTyped.Batch.once`](../../proofs/ThorTypedBatch.lean#L32), [`ThorTyped.Batch.visible`](../../proofs/ThorTypedBatch.lean#L122) | Word stores, captured places, left-to-right effects and overlapping writes. No arbitrary aggregate destructuring. |
| [`emit-policy`](../language-rules.md#emit-policy) | gate | effective policy and noAlloc | [`ThorChecks.inherited`](../../proofs/ThorChecks.lean#L31), [`ThorStatic.policies`](../../proofs/ThorStatic.lean#L39) | One effective configuration per typed region, with inheritance checked separately. |
| [`emit-sdk`](../language-rules.md#emit-sdk) | delivery | build history, resources and evidence | — | Outside the typed computation. Separate cache, resource, SDK and certificate obligations apply. |
| [`emit-tracing`](../language-rules.md#emit-tracing) | fragment | tracking hooks | [`ThorTrace.off`](../../proofs/ThorTrace.lean#L34), [`ThorTrace.once`](../../proofs/ThorTrace.lean#L37) | Entry and hook selection in the separate instrumentation model. |
| [`emit-certificate`](../language-rules.md#emit-certificate) | delivery | build history, resources and evidence | — | Outside the typed computation. Separate cache, resource, SDK and certificate obligations apply. |

## Typed production replay

These fragments apply only inside the [Core 5 grammar](translation-production.md).
All other rules lack a concrete Core 5 reader. No whole case gains proof credit.

| Rule | Checked fragment |
| --- | --- |
| `program-odin` | one unchanged native result check |
| `names-location` | read and bound spans, generated helper location |
| `eval-order` | ordered calls, stores and final read |
| `emit-assignment` | one slice element per word store |
| `eval-exit` | one explicit word result per procedure |
| `eval-defer` | generated cleanup after snapshot |
| `storage-access` | one live writable word slice |
| `storage-clean` | one scoped slot with its original allocator |
| `scope-owner` | one zeroed machine-int slice |
| `binding-immutable` | one fixed callback binding |
| `index-sequence` | in-range literal word indices including from-end reads |
| `phase-run` | forced closed unary word call |
| `phase-policy` | normal mode, explicit vs runtime proc |
| `names-scope` | distinct local names and closed unary declarations |
| `phase-cache` | recheck delivered bytes regardless of hit history |
| `emit-private` | first unused prefix, owner slot and helper capture |
| `emit-certificate` | all v1 controls, source and output inventory |

## Case inventory

Use each listed rule’s operation and limit above together with
the [case contract](translation-cases.json). A restriction takes precedence over all links.

| Case | Layer | Restriction | Applicable rules |
| --- | --- | --- | --- |
| `boundary/package` | reader | — | `program-selection` |
| `boundary/comment` | reader | — | `names-location` |
| `boundary/selector-call` | reader | — | `names-scope`, `eval-order` |
| `boundary/empty` | reader | — | `program-odin` |
| `boundary/bad` | reader | rejection | `tool-errors` |
| `boundary/tags` | reader | classify-first | `program-odin`, `tool-errors` |
| `boundary/native-asm` | reader | opaque | `program-odin` |
| `syntax/unit` | reader | — | `program-selection` |
| `syntax/trivia` | reader | — | `names-location` |
| `syntax/imports` | reader | — | `names-import`, `emit-sdk`, `basic-import`, `names-using` |
| `syntax/external` | reader | external-contract | `program-odin`, `emit-resources` |
| `syntax/attributes` | reader | — | `attr-ignore`, `attr-unused`, `attr-no-alloc`, `contract-check`, `program-odin` |
| `syntax/storage` | reader | — | `binding-immutable`, `scope-owner`, `emit-readonly`, `eval-order`, `emit-assignment`, `index-sequence`, `expr-struct`, `expr-power`, `switch-skip` |
| `syntax/names` | reader | — | `names-import`, `names-scope`, `names-using`, `emit-conversion` |
| `syntax/arguments` | reader | — | `call-default`, `call-type`, `binding-slice`, `call-site`, `program-odin` |
| `syntax/poly` | reader | — | `call-type`, `fn-specialize`, `call-query` |
| `syntax/nominal` | reader | — | `program-odin`, `expr-struct` |
| `syntax/sequence` | reader | — | `expr-array`, `expr-struct`, `emit-conversion`, `program-odin` |
| `syntax/pointer` | reader | — | `program-odin`, `storage-access` |
| `syntax/procedure` | reader | — | `fn-tail`, `fn-input`, `fn-result`, `fn-named`, `fn-specialize`, `program-odin`, `fn-callback`, `call-type`, `contract-check`, `call-default`, `names-scope` |
| `syntax/extension-set` | reader | — | `collection-set` |
| `syntax/directives` | reader | — | `names-location`, `emit-resources`, `phase-policy`, `attr-no-alloc`, `program-odin`, `emit-policy` |
| `syntax/unsafe` | reader | foreign-or-native | `program-odin` |
| `syntax/literal` | reader | — | `number-big`, `program-odin`, `emit-conversion`, `expr-array`, `expr-struct` |
| `syntax/format` | reader | — | `format-fields`, `format-life` |
| `syntax/unary` | reader | — | `expr-power`, `number-big`, `program-odin`, `eval-order`, `emit-conversion` |
| `syntax/binary` | reader | — | `expr-membership`, `expr-interval`, `expr-constraint`, `expr-concat`, `expr-repeat`, `expr-power`, `expr-struct`, `eval-choice`, `number-big`, `program-odin`, `eval-order` |
| `syntax/conversion` | reader | — | `emit-conversion`, `program-odin` |
| `syntax/call` | reader | — | `call-default`, `call-type`, `call-query`, `call-site`, `fn-callback`, `expr-extrema`, `eval-order` |
| `syntax/spread` | reader | — | `expr-extrema`, `program-odin` |
| `syntax/location` | reader | — | `index-sequence`, `index-view`, `program-odin` |
| `syntax/iteration` | reader | — | `loop-typed`, `eval-exit`, `expr-interval` |
| `syntax/collection` | reader | — | `collection-build` |
| `syntax/selection` | reader | — | `expr-ternary`, `eval-choice`, `eval-exit` |
| `syntax/static-selection` | reader | — | `phase-policy`, `eval-choice` |
| `syntax/switch` | reader | — | `switch-compare`, `program-odin`, `switch-skip`, `switch-result` |
| `syntax/results` | reader | — | `switch-result`, `switch-skip` |
| `syntax/optional` | reader | — | `optional-list`, `eval-choice`, `eval-exit`, `optional-return`, `optional-panic` |
| `syntax/scope` | reader | — | `scope-owner`, `eval-defer`, `emit-private`, `eval-order`, `eval-exit`, `eval-trap` |
| `syntax/jump` | reader | — | `eval-exit`, `fn-result`, `fn-tail` |
| `syntax/run` | reader | — | `phase-run`, `phase-cache`, `phase-policy` |
| `syntax/static-switch` | reader | — | `phase-switch` |
| `spelling/immutable` | reader | — | `binding-immutable`, `call-site` |
| `spelling/scoped` | reader | — | `scope-owner` |
| `spelling/imports` | reader | — | `names-import` |
| `spelling/function` | reader | — | `fn-input`, `fn-callback`, `fn-tail` |
| `spelling/collection` | reader | — | `collection-set` |
| `spelling/string` | reader | — | `format-fields` |
| `spelling/power-store` | reader | — | `expr-power`, `emit-assignment` |
| `spelling/unpack` | reader | — | `program-odin`, `eval-order` |
| `spelling/panic` | reader | — | `optional-panic`, `program-migration` |
| `spelling/unsupported-step` | reader | unsupported | `tool-errors` |
| `spelling/undefined` | reader | unsupported | `program-odin` |
| `annotation/thor-attributes` | reader | — | `attr-unused`, `attr-ignore`, `attr-no-alloc`, `contract-check` |
| `annotation/phase` | reader | — | `phase-run`, `phase-policy`, `phase-switch` |
| `annotation/permission` | reader | — | `binding-slice` |
| `annotation/source` | reader | — | `names-location`, `call-site` |
| `annotation/resource` | reader | — | `emit-resources` |
| `annotation/policy` | reader | — | `emit-policy`, `eval-trap` |
| `annotation/native` | reader | — | `program-odin` |
| `annotation/file` | reader | — | `program-selection`, `emit-policy`, `attr-no-alloc` |
| `annotation/legacy` | reader | — | `program-odin`, `tool-errors` |
| `annotation/metadata` | reader | — | `program-odin` |
| `options/feature` | reader | — | `emit-policy`, `names-using`, `eval-trap` |
| `options/vet` | reader | companion | `emit-policy`, `tool-errors` |
| `options/vet-allocation` | reader | — | `attr-no-alloc` |
| `options/analysis` | reader | companion | `emit-policy` |
| `invoke/render` | production | — | `emit-policy`, `eval-order` |
| `invoke/tags` | production | — | `program-odin` |
| `invoke/intern` | production | — | `names-scope` |
| `invoke/reuse` | production | — | `phase-cache`, `binding-slice` |
| `invoke/publish` | production | companion | `tool-errors` |
| `invoke/definition` | production | — | `program-odin` |
| `invoke/match` | production | — | `program-odin` |
| `invoke/text` | production | — | `emit-private`, `names-location` |
| `invoke/data` | production | — | `program-odin` |
| `invoke/build` | production | — | `program-selection`, `phase-cache` |
| `invoke/state` | production | — | `emit-tracing` |
| `invoke/failure` | production | — | `tool-errors` |
| `invoke/output` | production | — | `tool-errors` |
| `attribute/build` | reader | — | `program-selection` |
| `attribute/representation` | reader | — | `program-odin` |
| `attribute/internal` | reader | — | `tool-errors` |
| `derive/identity` | production | — | `names-scope` |
| `derive/encoding` | production | check-representation | `program-odin` |
| `fragment/source` | production | — | `names-location`, `program-odin` |
| `fragment/generated` | production | — | `names-location`, `emit-private` |
| `fragment/compose` | production | — | `names-location`, `eval-order` |
| `fragment/map` | production | — | `names-location`, `emit-tracing` |
| `fragment/witness` | production | — | `emit-certificate` |
| `emit/copy` | production | — | `names-location`, `program-odin` |
| `emit/insert` | production | — | `names-location`, `emit-private` |
| `emit/call` | production | — | `call-site`, `emit-private`, `eval-order` |
| `emit/combine` | production | — | `eval-order`, `names-location` |
| `emit/map` | production | — | `names-location`, `emit-tracing` |
| `emit/witness` | production | — | `emit-certificate` |
| `module/big` | semantics | — | `number-big`, `storage-clean` |
| `module/numeric` | semantics | — | `expr-power`, `expr-extrema`, `number-big` |
| `module/set` | semantics | — | `collection-set` |
| `module/comprehension` | semantics | — | `collection-build` |
| `module/sequence` | semantics | — | `loop-typed`, `index-sequence`, `index-view` |
| `module/pure` | semantics | — | `fn-input`, `fn-callback`, `fn-result` |
| `module/optional` | semantics | — | `optional-panic`, `optional-list`, `optional-return` |
| `module/eval` | semantics | — | `phase-run`, `phase-policy` |
| `module/scope` | semantics | — | `scope-owner`, `storage-clean` |
| `module/format` | semantics | — | `format-fields`, `format-helpers` |
| `module/temporary` | semantics | — | `format-life`, `storage-clean` |
| `native/type` | semantics | — | `program-odin`, `emit-private` |
| `native/query` | semantics | — | `call-query`, `emit-private` |
| `native/pack` | semantics | — | `program-odin`, `eval-order` |
| `native/zip` | semantics | — | `program-odin`, `eval-order`, `basic-zip`, `call-type` |
| `native/value` | semantics | — | `program-odin`, `storage-clean` |
| `native/location` | semantics | — | `names-location`, `emit-private` |
| `native/panic` | semantics | — | `switch-result`, `eval-trap` |
| `policy/language` | semantics | — | `program-odin`, `program-migration`, `emit-policy` |
| `policy/phase` | semantics | — | `phase-policy`, `phase-switch`, `phase-cache` |
| `policy/fold` | semantics | — | `phase-policy`, `phase-run` |
| `policy/assert-type` | semantics | — | `emit-policy`, `eval-trap` |
| `policy/bounds` | semantics | — | `eval-trap`, `emit-policy` |
| `policy/assertions` | semantics | — | `eval-trap`, `emit-policy` |
| `policy/build` | semantics | — | `eval-order`, `storage-clean` |
| `policy/purpose` | semantics | — | `call-query`, `emit-policy` |
| `policy/environment` | semantics | — | `program-selection`, `emit-sdk`, `phase-run` |
| `policy/instrumentation` | semantics | — | `emit-tracing` |
| `policy/cache` | semantics | — | `phase-cache` |
| `clause/read` | semantics | — | `contract-read` |
| `clause/write` | semantics | — | `contract-write` |
| `clause/exclusive` | semantics | — | `contract-exclusive` |
| `clause/consume` | semantics | — | `contract-consume` |
| `clause/take` | semantics | — | `contract-take` |
| `clause/owns` | semantics | — | `contract-owns`, `contract-take` |
| `clause/drain` | semantics | — | `contract-drain` |
| `clause/view` | semantics | — | `contract-return-view` |
| `clause/owned` | semantics | — | `contract-return-owned` |
| `effect/guard` | semantics | — | `contract-guard` |
| `effect/worker` | semantics | — | `contract-worker`, `basic-pmap` |
| `effect/ticket` | semantics | — | `contract-shared` |
| `effect/generation` | semantics | — | `storage-generation`, `storage-access` |
| `effect/named` | semantics | — | `fn-named`, `fn-result`, `storage-clean` |
| `effect/propagation` | semantics | — | `optional-return`, `eval-choice` |
| `effect/evidence` | semantics | — | `emit-certificate` |
| `effect/analysis` | semantics | companion | `vet-verdict` |
| `effect/editing` | semantics | companion | `vet-edit` |
| `effect/unclassified` | semantics | unsupported | `program-odin`, `tool-errors` |
| `basic/parallel` | semantics | — | `basic-pmap`, `contract-worker` |
| `basic/hash` | semantics | — | `basic-hash` |
| `basic/graph` | semantics | — | `basic-clone` |
| `basic/set` | semantics | — | `collection-set`, `basic-import` |
| `basic/zip` | semantics | — | `basic-zip` |
| `basic/print` | semantics | library-contract | `basic-reduce`, `format-helpers` |
| `basic/table` | semantics | library-contract | `basic-reduce`, `format-helpers` |
| `basic/inspect` | semantics | library-contract | `basic-import`, `call-query` |
| `basic/swap` | semantics | — | `basic-import`, `emit-assignment` |
| `basic/arena` | semantics | — | `basic-arena` |
| `basic/sort` | semantics | — | `basic-sort` |
| `basic/parse` | semantics | library-contract | `basic-import`, `emit-conversion` |
| `basic/text` | semantics | library-contract | `basic-import`, `basic-reduce` |
| `basic/io` | semantics | library-contract | `basic-import` |
| `basic/clone` | semantics | library-contract | `basic-import`, `basic-reduce` |
| `basic/transform` | semantics | — | `basic-map` |
| `basic/reduce` | semantics | — | `basic-reduce` |
| `basic/range` | semantics | library-contract | `basic-reduce` |
| `basic/unicode` | semantics | library-contract | `basic-reduce` |
| `basic/random` | semantics | library-contract | `basic-reduce`, `call-site` |
| `operator/optional` | semantics | — | `optional-list` |
| `operator/condition` | semantics | — | `expr-ternary` |
| `operator/static` | semantics | — | `phase-policy` |
| `operator/exclusive-end` | semantics | — | `expr-interval` |
| `operator/inclusive-end` | semantics | — | `expr-interval` |
| `operator/lazy` | semantics | — | `eval-choice` |
| `operator/equality` | semantics | — | `program-odin`, `eval-order`, `number-big`, `collection-set` |
| `operator/order` | semantics | — | `program-odin`, `eval-order`, `number-big` |
| `operator/membership` | semantics | — | `expr-membership`, `expr-interval`, `expr-constraint`, `collection-set` |
| `operator/concat` | semantics | — | `expr-concat` |
| `operator/power` | semantics | — | `expr-power` |
| `operator/product` | semantics | — | `expr-repeat`, `expr-struct`, `number-big`, `program-odin` |
| `operator/difference` | semantics | — | `expr-struct`, `number-big`, `program-odin`, `collection-set` |
| `operator/arithmetic` | semantics | — | `expr-struct`, `number-big`, `program-odin` |
| `operator/set-or-bitwise` | semantics | — | `program-odin`, `eval-order`, `collection-set` |
| `operator/native` | semantics | foreign-or-native | `program-odin`, `eval-order` |
| `flag/PureFunction` | reader | — | `fn-input`, `fn-result`, `fn-named` |
| `flag/PureFunctionType` | reader | — | `fn-callback` |
| `flag/ImplicitReturn` | reader | — | `fn-tail` |
| `flag/MatrixRowMajor` | reader | foreign-or-native | `program-odin` |
| `flag/MatrixColumnMajor` | reader | foreign-or-native | `program-odin` |
| `role/group` | reader | — | `program-odin`, `eval-order` |
| `role/prefix` | reader | — | `program-odin`, `storage-access`, `number-big` |
| `role/suffix` | reader | — | `program-odin`, `storage-access` |
| `role/unsupported-step` | reader | unsupported | `tool-errors` |
| `role/undefined` | reader | unsupported | `program-odin` |
| `role/member` | reader | — | `names-scope`, `call-site` |
| `role/declaration` | reader | — | `binding-immutable`, `scope-owner`, `call-default` |
| `role/directive` | reader | — | `contract-check`, `emit-policy`, `call-type`, `phase-run` |
| `role/write` | reader | — | `emit-assignment`, `eval-order`, `expr-struct`, `expr-power`, `collection-set`, `number-big` |
| `role/expand` | reader | — | `program-odin`, `eval-order` |
| `edit/field-permission` | production | — | `binding-slice` |
| `edit/metadata` | production | — | `call-site` |
| `edit/procedure` | production | — | `fn-input`, `fn-callback` |
| `edit/scoped` | production | — | `scope-owner` |
| `edit/immutable` | production | — | `binding-immutable` |
| `render/node` | production | — | `program-odin` |
| `render/kind` | production | — | `program-odin` |
| `render/early-rules` | production | — | `emit-policy`, `eval-order` |
| `render/runtime` | production | — | `phase-policy`, `binding-slice`, `tool-errors` |
| `render/filter-attributes` | production | — | `attr-unused`, `attr-ignore`, `attr-no-alloc`, `contract-check` |
| `render/attribute-key` | production | — | `names-scope` |
| `render/config-name` | production | — | `program-odin`, `phase-policy` |
| `render/rebase` | production | — | `emit-resources` |
| `render/blocked` | production | — | `tool-errors` |
| `render/logical` | production | — | `number-big` |
| `render/switch-value` | production | — | `switch-result` |
| `render/witness` | production | — | `collection-build`, `emit-policy` |
| `render/result-type` | production | — | `call-query` |
| `render/fold` | production | — | `phase-run`, `phase-policy`, `phase-cache` |
| `render/source` | production | — | `names-location` |
| `render/ignored` | production | — | `fn-input` |
| `render/fallback` | production | — | `optional-list` |
| `render/interval` | production | — | `expr-membership`, `expr-interval`, `expr-constraint` |
| `render/big-storage` | production | — | `number-big`, `fn-input` |
| `render/pure-memory` | production | — | `fn-result`, `storage-clean` |
| `render/terminating-statement` | production | — | `eval-trap` |
| `render/conditional-check` | production | — | `fn-input`, `contract-check` |
| `render/auto-cast` | production | — | `emit-conversion` |
| `render/local-type` | production | — | `emit-conversion` |
| `render/conversion` | production | — | `emit-conversion` |
| `render/operands` | production | — | `emit-conversion`, `fn-input` |
| `render/procedure` | production | — | `names-location`, `fn-specialize` |
| `render/body` | production | — | `fn-result`, `scope-owner` |
| `render/signature` | production | — | `fn-callback` |
| `render/result-field` | production | — | `call-query`, `fn-result` |
| `render/temporary-frame` | production | — | `format-life` |
| `render/type-place` | production | — | `emit-assignment`, `tool-errors` |
| `render/typed-rules` | production | — | `emit-policy`, `eval-order` |
| `render/typed-arithmetic` | production | — | `expr-struct`, `number-big` |
| `render/big-arithmetic` | production | — | `number-big` |
| `render/power-store` | production | — | `expr-power`, `format-life` |
| `render/temporary-expression` | production | — | `format-life` |
| `render/pure-return` | production | — | `fn-tail`, `fn-result`, `eval-exit` |
| `render/switch-target` | production | — | `switch-result`, `switch-skip`, `eval-exit` |
| `render/switch-expr` | production | — | `switch-result`, `phase-switch`, `eval-order` |
| `render/comparison` | production | — | `switch-compare` |
| `render/compile-switch` | production | — | `phase-switch` |
| `render/comprehension` | production | — | `collection-build` |
| `render/call` | production | — | `call-type`, `expr-extrema` |
| `render/extrema` | production | — | `expr-extrema` |
| `render/indexed-store` | production | — | `emit-assignment`, `index-sequence`, `index-view` |
| `render/typed-loop` | production | — | `loop-typed` |
| `render/frame-isolation` | production | — | `format-life`, `emit-private` |
| `render/checked-call` | production | — | `fn-callback`, `fn-specialize` |
| `render/format` | production | — | `format-fields`, `format-life` |
| `render/optional` | production | — | `optional-list`, `eval-choice` |
| `render/identifier` | production | — | `names-scope`, `names-import` |
| `render/range` | production | — | `loop-typed`, `collection-set` |
| `render/set` | production | — | `collection-set` |
| `render/array` | production | — | `expr-array` |
| `render/binary` | production | — | `expr-power`, `expr-membership`, `expr-repeat`, `expr-concat` |
| `render/concatenation` | production | — | `expr-concat` |
| `render/power` | production | — | `expr-power` |
| `render/repeat` | production | — | `expr-repeat` |
| `render/panic` | production | — | `optional-panic` |
| `render/format-check` | production | — | `format-helpers` |
| `render/subscript` | production | — | `index-sequence`, `index-view` |
| `render/readonly-plan` | production | — | `emit-readonly` |
| `render/child-context` | production | — | `emit-conversion`, `phase-policy` |
| `render/ternary` | production | — | `expr-ternary` |
| `render/replacement-list` | production | — | `program-odin` |
| `render/switch-argument` | production | — | `switch-result` |
| `render/children` | production | — | `eval-order`, `switch-result`, `number-big` |
| `render/omissions` | production | — | `call-default`, `call-site`, `fn-callback` |
| `render/tail` | production | — | `fn-tail` |
| `render/readonly-attribute` | production | — | `emit-readonly` |
| `render/file-policy` | production | — | `names-using`, `emit-policy` |
| `render/block-inserts` | production | — | `attr-unused`, `storage-access`, `emit-private` |
| `render/case-inserts` | production | — | `emit-private`, `eval-defer` |
| `render/splice` | production | — | `program-odin`, `emit-private`, `names-location` |
| `render/declaration-helpers` | production | — | `emit-private` |
| `dialect/precedence-9` | reader | — | `expr-concat` |
| `dialect/precedence-12` | reader | — | `expr-power` |
| `dialect/main-526` | reader | — | `program-selection` |
| `dialect/main-562` | reader | — | `program-migration` |
| `dialect/tokenizer-672` | reader | — | `format-fields` |
| `dialect/tokenizer-791` | reader | — | `expr-power`, `emit-assignment` |
| `dialect/tokenizer-932` | reader | — | `expr-concat` |
| `dialect/thor_expressions-174` | reader | — | `fn-tail` |
| `dialect/thor_expressions-357` | reader | — | `format-fields` |
| `dialect/thor_expressions-368` | reader | — | `format-fields` |
| `dialect/thor_expressions-374` | reader | — | `format-fields` |
| `dialect/parser-4138` | reader | — | `binding-immutable`, `names-location` |
| `dialect/parser-123` | reader | — | `optional-panic`, `tool-errors` |
| `dialect/parser-192` | reader | — | `program-selection` |
| `dialect/parser-344` | reader | — | `phase-switch` |
| `dialect/parser-1013` | reader | — | `loop-typed` |
| `dialect/parser-1026` | reader | — | `expr-membership` |
| `dialect/parser-1034` | reader | — | `loop-typed` |
| `dialect/parser-1116` | reader | — | `switch-compare` |
| `dialect/parser-1226` | reader | — | `contract-check`, `contract-guard` |
| `dialect/parser-1530` | reader | — | `phase-switch` |
| `dialect/parser-1659` | reader | — | `switch-skip`, `names-location` |
| `dialect/parser-1914` | reader | — | `binding-slice` |
| `dialect/parser-2058` | reader | — | `binding-slice` |
| `dialect/parser-2130` | reader | — | `call-site` |
| `dialect/parser-2492` | reader | — | `fn-input`, `fn-callback` |
| `dialect/parser-2504` | reader | — | `collection-set` |
| `dialect/parser-2507` | reader | — | `switch-result` |
| `dialect/parser-2524` | reader | — | `format-fields` |
| `dialect/parser-2535` | reader | — | `optional-list` |
| `dialect/parser-2560` | reader | — | `phase-run`, `phase-policy` |
| `dialect/parser-2636` | reader | — | `switch-result`, `switch-skip` |
| `dialect/parser-2766` | reader | — | `expr-constraint` |
| `dialect/parser-2782` | reader | — | `fn-tail` |
| `dialect/parser-2854` | reader | — | `collection-build` |
| `dialect/parser-2903` | reader | — | `expr-array` |
| `dialect/parser-2918` | reader | — | `expr-array` |
| `dialect/parser-3050` | reader | — | `expr-constraint` |
| `dialect/parser-3142` | reader | — | `expr-constraint` |
| `dialect/parser-3432` | reader | — | `collection-build` |
| `dialect/parser-3481` | reader | — | `phase-policy`, `program-migration` |
| `dialect/parser-3487` | reader | — | `phase-policy` |
| `dialect/parser-3489` | reader | — | `phase-policy` |
| `dialect/parser-3492` | reader | — | `phase-policy` |
| `dialect/parser-3714` | reader | — | `optional-panic` |
| `dialect/parser-3751` | reader | — | `collection-set` |
| `dialect/parser-3765` | reader | — | `expr-concat` |
| `dialect/parser-3853` | reader | — | `expr-power` |
| `dialect/parser-3883` | reader | — | `expr-ternary` |
| `dialect/parser-3925` | reader | — | `optional-list` |
| `dialect/parser-3937` | reader | — | `expr-membership`, `expr-interval` |
| `dialect/parser-3984` | reader | — | `scope-owner` |
| `dialect/parser-4133` | reader | — | `binding-immutable` |
| `dialect/parser-4140` | reader | — | `binding-immutable`, `tool-errors` |
| `dialect/parser-4147` | reader | — | `switch-result`, `number-big` |
| `dialect/parser-4222` | reader | — | `names-import` |
| `dialect/parser-4248` | reader | — | `names-import` |
