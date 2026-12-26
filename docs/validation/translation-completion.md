# Roadmap to verified Thor-to-Odin translation

The [Core roadmap](translation-core.md) tracks current work toward the [release goal](translation-release.md). This eleven-stage roadmap records the foundations. Stage 10 reached conditional
soundness for the admitted fragments. The [hybrid production roadmap](translation-hybrid.md)
expands Stage 11 into seven parts. The goal is an ahead-of-time proof of the
shipping transpiler. Keep the independent checking path opt-in.
Numbers here supersede the earlier
[9–15 work plan](translation-roadmap.md), which tracked prototypes.

Use the [certificate approach](translation-certificates.md) as independent
evidence alongside the production proofs. Track progress
in the [obligation report](translation-coverage.md), [scope and input
evidence](translation-input.md) and [checkpoint log](translation-progress.md).
A new language form needs the scope and input work in stages 1 and 2 before
a later stage can claim a result for it.

## What “fully verified” would mean

1. **Soundness.** Every output the production transpiler emits for valid
   input must preserve the specified Thor behavior. Stage 10 establishes
   a conditional claim for outputs accepted by the independent checker.
2. **Coverage.** Every valid program must yield a translation under the
   stated assumptions. Prove this by constructing the translation for
   each language case and their compositions.
3. **Delivery.** The compiler path users run must actually deliver that
   guarantee. Checking every successful build can prevent wrong output from
   being released, but an emitter that sometimes fails still falls short of
   the promise to translate every valid program.

Use the [language judgments](../language-rules.md#how-to-read-a-program).
Fix the input files, dependencies, target, toolchain and flags. Assume the
required compile-time computations finish, the source meets its specified
preconditions and sufficient resources are available. Runtime divergence is
observable. For deterministic behavior preserve results, ordered effects,
visible storage, exits and traps. Where the source permits several behaviors,
every target behavior must be permitted and required progress must survive.

The boundary is the emitted Odin. Record the precise assumptions about
inherited Odin semantics, libraries, external calls and the proof checker.
The Odin compiler, machine code, OS and foreign implementations remain
outside this claim. Correctly translating a source program with a memory
error does not make it safe.

## Work in order

The five parts of the [certificate approach](translation-certificates.md)
are activities to repeat for each family of language rules. The eleven
steps below set their order of implementation. Each of the 94 current
rules has one primary assignment, including the companion work. A proof
can depend on many other rules. Review the scope in step 1 throughout
the work, starting with the cases required for the first assignment proof.

Each step builds on existing partial results. For each new rule, connect
its formal definition, theorem, emitted evidence, independent check and
composition in the same change. Exercise a fresh combination and a
deliberately incorrect translation, including one where the producer
updates the certificate to match the error. A passing example alone
cannot close a step.

### 1. Define the scope and account for every translation case

Start with the [review manifest](translation-review.md). Split broad goals
into cases covering actual grammar alternatives, nested emitter branches,
intentional erasure, generated helpers and configuration differences.
Distinguish inherited operations with an explicit contract from new Thor
semantics. List the remaining trusted inputs and the proof that would
remove each assumption. Resolve ambiguities against the specification
before using the implementation as evidence.

**Done when** every in-scope form has a stated meaning and a named proof
obligation, including the conditions that require rejection. Additions
must make the inventory check fail until reviewed. A file fingerprint
alone cannot establish exhaustiveness.

**Checkpoint, December 15.** The [stage 1 inventory](translation-review.md#stage-1-scope)
covers the current reviewed surface. Reopen it when that surface changes.
A claim that every possible source derivation is covered still requires
the later formal coverage argument.

### 2. Connect actual files to typed operations

Independently check which files and resources were selected, tokenization,
parsing, scopes, declaration identity, types, permissions and source
locations on both sides. Start with the grammar needed by step 3. Carry
the same evidence through every later extension. Prevent the producer
from choosing the meaning of its own output.

**Done when** a checked derivation from the actual inputs and emitted
files determines the operations used in each proof. A swapped binding of
the same type, stale dependency or omitted operation invalidates it.
Any remaining trusted reader limits the claim to its assumed fidelity.

This covers `program-selection`, `program-odin`, `emit-sdk`, `emit-resources`,
`names-scope`, `names-import`, `names-using`, `names-location`, `binding-immutable`,
`binding-slice`, `emit-private`, `emit-readonly`.

**Checkpoint, December 15.** The [file and package derivations](translation-input.md)
now reach the first stage 3 assignment grammar. `ThorPackage.active_image`
links each active file and its typed plan to the exact emitted bytes.
The host supplies filesystem observations and support-library identities.
General project proofs retain their current reader assumptions. Require
the same input link when extending the grammar in stages 3 through 9.

### 3. Prove evaluation order and assignment destinations

Derive the operand relation required by `ThorTranslation.validated_sim`
from the checked child operations. Start with a parallel assignment whose
first destination is indexed and whose later operand changes the base.
Prove the captured location, evaluation order and visible stores. Include
negative indices, slices, overlapping destinations, short circuits,
permission checks, bounds policies and abrupt exits.

**Done when** the proof handles arbitrary admitted operand expressions
without assuming their equivalence. Reject duplicated calls, a reread of
the changed base and a write after an exit, even if final values coincide.

This covers `eval-order`, `eval-choice`, `eval-trap`, `index-sequence`,
`index-view`, `emit-assignment`.

**Checkpoint, December 15.** The [evaluation checker](translation-input.md#check-evaluation-and-stores)
connects the byte derivation to assignment behavior for the current
integer and slice grammar. `ThorEvaluation.children` supplies the local
operand relation, `saved_cell` fixes the captured address, and
`assignment` proves the target schedule. File and package replay connect
these results to real output. Keep the same input and behavior checks
when extending the grammar. General expressions, helper implementations
and whole-project composition still have separate obligations.

### 4. Close expression and control-flow composition

Prove the remaining scalar and aggregate rewrites at actual widths and
rounding rules. Compose nested choices, switches, iteration, named results,
implicit returns, early exits and deferred actions. Establish the source
and target order of snapshots, stores and cleanup. Connect finite loop
observations to termination, traps and infinite executions.

**Done when** arbitrary admitted nesting follows by induction or a
simulation argument. A bounded number of loop iterations is never used
to justify a claim about all executions.

This covers `expr-array`, `expr-membership`, `expr-interval`, `expr-ternary`,
`expr-repeat`, `expr-concat`, `expr-power`, `expr-struct`, `expr-extrema`,
`emit-conversion`, `loop-typed`, `eval-exit`, `eval-defer`, `switch-result`,
`switch-skip`, `switch-compare`, `optional-panic`, `optional-list`,
`optional-return`, `fn-tail`.

**Checkpoint, December 15.** [Structured execution](translation-model.md#structured-control-and-infinite-execution)
now has induction over admitted expressions and blocks, simulation for
all prefixes and a separate characterization of infinite executions.
[File and package replay](translation-input.md#check-structured-control)
instantiate it for a closed integer grammar. All twenty families have
model evidence. Only the listed byte productions have this replay.
Keep additional shapes, runtime assumptions and type selection visible
when extending the reader. See Stage 5 for behavior inside scalar calls.

### 5. Prove calls, specialization and callbacks

Give distinct instantiations of one source node separate identities.
Check overload selection, constraints, default arguments, type queries,
caller metadata, direct and indirect calls, lifted callbacks and recursion.
Relate each caller environment to the callee and back. Include a generic
procedure instantiated twice with different result types in one expression.

**Done when** the checker derives the selected operation and result slots
at every call. Substituting a different same-signature callback or reusing
another specialization's proof fails. Recursive proofs do not rely on
a maximum call depth.

This covers `expr-constraint`, `call-default`, `call-type`, `call-query`,
`call-site`, `fn-specialize`, `fn-callback`.

**Checkpoint, December 15.** [Call execution](translation-model.md#specialized-calls-and-recursion)
covers all seven families for a closed scalar model. A finite graph binds
the declaration, input and callback identities, dependent type and ordered
outputs. A continuation proof compares the source schedule with compiled
entries at every recursion depth. [Byte replay](translation-input.md#check-scalar-calls)
checks the listed file and singleton package forms, including a generic
procedure instantiated twice in one expression. The wider resolution rules
and ownership-bearing calls still have separate obligations. Carry this
frame relation into Stage 6.

### 6. Connect storage, ownership and cleanup across calls

Relate allocations up to fresh identity renaming while preserving aliases,
generations, view permissions and the live part of storage. Follow a
returned owner through allocation, transfer, caller use and cleanup. Include
borrowed inputs, nested owners, relocation, partial initialization,
allocation failure, scratch storage and deferred cleanup.

**Done when** the relation survives every admitted read, mutation,
transfer and exit. Returning the wrong alias, destroying a returned owner
or retaining a temporary past its lifetime fails the appropriate check.

This covers `storage-generation`, `storage-access`, `storage-clean`, `format-life`,
`fn-input`, `fn-result`, `fn-named`, `scope-owner`.

**Checkpoint, December 15.** [Live storage and handoff](translation-model.md#storage-across-calls)
cover all eight families in the admitted model. The [source and byte
reader](translation-input.md#check-storage-across-calls) checks scoped
integer slices, clone and forwarding wrappers, and a temporary formatting
expression. The proof includes arbitrary renaming, nested result trees,
rollback and relocation at the model level. General provenance extraction,
runtime implementation and composition with arbitrary control flow
remain separate obligations. Stage 7 addresses static enforcement.

### 7. Prove mandatory static checks and ownership contracts

Check both bodies and callers, including conditional transfers, returned
views, failure paths and worker captures. Show when an annotation can be
erased. Keep proof of correct translation separate from proof that a
checked `fn` is safe under the caller contract. State the exact policy
for disabled assertions, unchecked bounds and inherited file settings.

**Done when** the same formal rules justify required diagnostics and
successful erasures. A claimed contract cannot certify its own body.
Source safety and its preservation must apply to the same inputs and flags.

This covers `contract-check`, `contract-read`, `contract-write`, `contract-exclusive`,
`contract-consume`, `contract-take`, `contract-owns`, `contract-drain`,
`contract-return-view`, `contract-return-owned`, `contract-guard`,
`contract-worker`, `contract-shared`, `attr-no-alloc`, `attr-unused`, `emit-policy`.

**Checkpoint, December 15.** The [mandatory checks](translation-model.md#mandatory-checks-and-erasure)
cover a resolved effect model and the [closed source forms](translation-input.md#check-ownership-contracts)
for this stage. Each family has a scoped obligation. The pure clone
theorem derives its caller from the reached storage state. Keep the
general extent and composition gaps open, including arbitrary call
graphs, fields, worker protocols and propagation of lexical settings.

### 8. Prove compile-time evaluation and reuse

Connect `#run` inputs, evaluation, diagnostics, serialization and
reconstruction to the runtime model. Check exact values and ownership
under each compile-time mode. Include transitive imports, resources,
target choices and configuration in the dependency argument.

**Done when** a reused result has the same permitted meaning as a
fresh evaluation. An incorrect cached result cannot acquire proof just
by matching a key. State any remaining trust in external evaluation.

This covers `phase-run`, `phase-policy`, `phase-switch`, `phase-cache`.

**Checkpoint, December 15.** The [compile-time proof](translation-model.md#compile-time-evaluation-and-reuse)
checks the [admitted file and package forms](translation-input.md#check-compile-time-results)
against exact Odin emission. It covers checked reuse even with incorrect
candidate contents and interrupted writes. It requires a faithful input
snapshot and runtime interfaces. General helper execution, additional
value layouts, arbitrary dependency graphs and production cache internals
remain outside the claim.

### 9. Verify generated helpers, packages and worker behavior

Connect formatting, big numbers, collections and generated support
packages to their contracts. Check layout, iteration, callback effects,
result positions, worker creation failure, cancellation where applicable,
joins and cleanup. Give native calls explicit preconditions and permitted
outcomes. Check the environment of unchanged Odin fragments.

**Done when** every generated operation has a proof or a published external
assumption, and every permitted target schedule satisfies source ordering
and progress requirements. Checking a package hash alone is insufficient.

This covers `format-fields`, `format-helpers`, `number-big`, `collection-build`,
`collection-set`, `basic-import`, `basic-map`, `basic-pmap`, `basic-sort`,
`basic-arena`, `basic-clone`, `basic-hash`, `basic-zip`, `basic-reduce`, `emit-tracing`.

**Checkpoint, December 15.** [Service replay](translation-input.md#check-generated-helpers)
checks three canonical families against complete emitted files. Fresh
and saved support packages share the same validation. The
[worker proofs](translation-model.md#parallel-completion) derive progress
and exact completion under the published native assumptions. The runtime
table covers all bundled production packages. Native implementation
correctness, general helper extraction and arbitrary user callbacks remain
outside the proof.

### 10. Establish one whole-project soundness theorem

Compose the checked derivations across files, packages, generated helpers
and entry points. Prove that the checker validates the same files passed
to Odin. Account for deliberate duplication, sharing and erasure. Prevent
unverified assumptions from crossing a package boundary unnoticed.

**Done when** Lean derives the preservation claim from checker acceptance
and the published assumptions alone. Unsupported input, malformed evidence,
a mismatch and resource exhaustion must remain distinct failures to certify.
At this milestone users can trust a successful check within scope, even
if some valid programs still cannot get a certificate.

This covers `emit-certificate`. This step uses all previous rule families.

**Checkpoint, December 15.** [Whole-project replay](translation-input.md#check-a-whole-project)
derives `ThorWhole.Correct` from kernel acceptance for eight source families.
It binds the proof to the application bytes supplied to an actual Odin
check. The proof includes a mixed compile-time and runtime composition.
The [boundary](translation-model.md#whole-project-acceptance) still excludes
arbitrary mixtures of constructs. The Stage 11 plan addresses this gap.

### 11. Prove coverage and connect it to the compiler users run

Follow the [seven-part hybrid plan](translation-hybrid.md). Start with
one signed slice read, including the actual parser, handwritten operations,
generated choices, output bytes and release path. Reuse the existing rule
proofs under proved adapters and then extend coverage by composition.

**Done when** every valid program yields a behavior-preserving translation
on the shipping path under the stated resource and termination conditions.
Prove this at compiler development time. A successful per-project check
cannot be a premise of the release theorem.

## Shared expression work after the indexing pilot

The following stages extend the hybrid plan. Each row identifies a reusable
result and the boundary that remains for the unrestricted release theorem.
The [checkpoint](translation-progress.md#current-checkpoint) records actual
runs. The [file checker](translation-input.md#nested-expression-helpers)
is a way to exercise the first shared implementation.

| Stage | Established in Lean | Remaining generalization |
| --- | --- | --- |
| 12. Source and scope | [Nearest lookup and typed free variables](../../proofs/ThorExprScope.lean) in the checked integer, slice and writer grammar. | Derive all scope, type and overload decisions from the production parser and resolver for arbitrary expressions. |
| 13. Evaluation | [Relative capture frames](../../proofs/ThorExprCapture.lean) recover the same operand locations, evaluation effects and saved destinations at every nesting depth. | Cover every storage representation and the lifetime of temporary values crossing calls. |
| 14. Emission | [Computed helper reconstruction](../../proofs/ThorExprEmission.lean) and exact partitioning of untouched bytes and edits. | Prove that parsing the generated Odin recovers each intended operation, including representations outside these templates. |
| 15. Composition | [Mixed subexpressions and overlapping stores](../../proofs/ThorExprComposition.lean) and [structured frame relocation](../../proofs/ThorExprTree.lean) including implicit propagation slots. | Derive the combined tree from general input and output files, including arbitrary interaction between lowering passes. |
| 16. Production | [Generated names and insertion policy](../../proofs/ThorExprPlan.lean), [ordered capture traversal](../../proofs/ThorExprNative.lean) and [cache and publication results](../../proofs/ThorExprDelivery.lean). | Prove the native visitor supplies exactly the modeled free uses, discharge the parser and arena premises and justify the host operations. |
| 17. Indexing | [Full-file expression replay](../../proofs/ThorExprReplay.lean) for nested signed keys, direct slice bases, shadowing, scalar calls, header replacement and multiple destinations. | Derive production output from input alone across every base, key, section, storage class and enclosing context. |

A release argument requires both the common proofs and a proof that every
eligible compiler execution meets their premises. The first place to extend
that argument is the visitor-to-symbol correspondence. The frame and
composition proofs can then be reused without specializing them to a
particular spelling, number of captures or depth.


## Companion work and release checks

Track migration, automated edits, vet verdicts and diagnostic locations
separately. Require migration to preserve the selected Odin behavior, edits
to preserve the promised configurations, diagnostics to identify the
offending source, and a safe verdict to have its own safety evidence.
These properties cannot follow solely from correct Odin generation.

This covers `program-migration`, `vet-edit`, `vet-verdict`, `attr-ignore`, `tool-errors`.

At every milestone publish new and remaining obligations, trusted assumptions,
counterexamples and rejected mutations. Run focused Lean and compiler tests,
then the relevant integration suites. Use the 52 projects to catch regressions.
Track ordinary cold and warm overhead against the existing 5% target and
report certificate generation and checking time separately. Keep search
limits unchanged. If a valid case exceeds them, record the coverage gap and
look for a constructive proof or a more efficient representation.
