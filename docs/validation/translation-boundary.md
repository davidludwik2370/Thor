# What a verified Thor translation means

This is the contract for [Core 1](translation-core.md). **The full compiler
does not yet satisfy a proved version of this contract.** The current Lean
results define the boundary, show how proofs cross it, and instantiate it
for the original expression model, [typed expressions](translation-typed.md)
and [typed statements](translation-flow.md).
They do not assume correct translation as part of the input.

## Claim and quantifiers

Fix a language revision and a supported configuration. For **every** valid
typed source in the published domain, the translation must produce a valid
typed target with the same public interface. For **every** permitted call
and initial state, the target must accept the call, have an execution and
produce only observations permitted by the source. When the source has
one possible observation, the target has exactly that observation.

[ThorBoundary.lean](../../proofs/ThorBoundary.lean) spells this out in
`Meaning`, `Refines` and `Correct`. Each interpretation must establish
the following obligations independently.

| Parameter | What a full interpretation must supply |
| --- | --- |
| `S` | Selected typed Thor modules, original declaration and use IDs, ordered operands, source locations, types and layout, places, effects, permissions and scope. Keep every active default, guard and delayed computation. |
| `T` | Typed Odin with its own validity and execution rules, including helpers, private names, storage and scopes. Determine behavior from the target itself. A source annotation claiming equivalence is insufficient. |
| `C` | Complete build request and permitted history, including exact dependency and resource snapshots, dialect, flags, target ABI, tool identities, cache state, work order, compile-time inputs and resource preconditions. Quantify over every admitted choice. |
| `A` | Public ABI, callable signatures, reflected names and types, layout and cross-module identity, expressed through a consistent correspondence. Ignore only unobservable private choices. |
| `I` | Every legal calling context including callbacks, heap, permissions, active loans and external state. Include startup even when no calls occur. Use a common logical encoding of addresses and allocations. |
| `O` | A complete run, including ordered effects, outcome and visible state. A source-independent correspondence can hide internal steps but must preserve observations and alias relationships. |

The valid domain is fixed before choosing the target. Neither compiler
success, a certificate, a test result nor the size of a proof search may
define it. Source validity follows the [language judgments](../language-rules.md).
For a restricted result publish its grammar, mode, input preconditions and
resource assumptions. Establish nonempty interpretations on reachable
inputs. Every valid input includes all permitted contexts. Do not discard
a failing input by strengthening a target precondition.

### Observations and limits

- Preserve values, types, visible locations, identity and aliasing, storage
  contents and liveness, ownership transfer, reads and writes with observable
  effects, external calls and I/O in order. Track generations through
  relocation and address reuse. Include callbacks, allocation failure,
  cleanup order and the point reached before a stop. Private temporaries
  may differ only when their presence is unobservable to any permitted context.
- Distinguish normal return, early control transfer, traps and failure.
  Account for every finite prefix of an infinite execution and distinguish
  silent divergence from termination and from getting stuck. No empty
  behavior set, fuel exhaustion, timeout or unsupported construct can stand
  in for successful execution. Include scheduling and required progress
  under explicit fairness assumptions. If a rule requires a particular
  outcome to remain possible, prove that separately in addition to refinement.
- Include mandatory compile-time observations, external inputs and the exact
  target reconstruction of host results. Assume terminating required source
  computations and adequate resources. A compiler loop under those
  conditions violates availability even if every file it ever emits is correct.
- Respect the effective checking policy at each site. Disabled assertions
  must omit their elided operands. In unchecked modes quantify over the
  operation's defined input domain. Keep assertion, type-assertion and
  bounds policies separate. Reuse must give the same specified observations
  as fresh work with the same inputs.

The inventory records five representative build profiles, four compile-time
modes and six target pairings. They are test dimensions, not a definition of
all valid configurations. Unsatisfied caller preconditions and behavior the
language leaves undefined get no added guarantee. Foreign calls require
named contracts. Native assembly is opaque. Preserve linkage and unmodified
regions or decline the claim. An unknown syntax node requires a concrete
classification. See the per-case restrictions in the JSON report.

### Success, failure and unsupported inputs

`Correct` requires availability as well as preservation. A build returning
`none` on any valid input violates it. For production, represent each possible
build path, including failure or nontermination, for the same request.

`Rejects` is a separate obligation for mandatory static errors. Use the same
build with its diagnostics, project its image for `Correct`, and require
both no runnable image and an appropriate error at the original location
for required rejection. Include phase ordering in the diagnostic judgment.
A crash cannot satisfy it. The two source judgments must be disjoint.
Uncovered evidence alone is never a reason to reject valid source.

`Sound` quantifies over arbitrary evidence. Verified requires a proof on the
actual source, target and configuration. Unsupported means the checker lacks
a derivation. Incorrect requires a demonstrated contradiction to a specific
requirement. A syntactic difference alone may be inconclusive. Soundness
constrains positive results only. Prove negative classifications separately
before treating them as evidence of compiler errors.

`viaCheck` needs a verified witness **for the actual output on every valid
input**. An always-unsupported checker can be sound. It cannot establish
this premise. A per-build replay establishes at most the covered instance.
`compose` carries validity, interface, permitted inputs, availability and
observations through consecutive translations. [Core 3](translation-flow.md)
establishes expression substitution and loop composition separately.

## First worked example

`ThorBoundary.Fragment.total` applies the contract to all six constructors
of [ThorTranslation.Source](../../proofs/ThorTranslation.lean). Intervals,
constant intervals, first-match selection, element access, fixed subscripts
and slices use arbitrary interpreted operand actions and starting worlds.
The result compares the full model stop or value **and** the post-state.
The checker recognizes the canonical plan. Its soundness follows from
`ThorTranslation.preserves`, then coverage follows by constructing the
canonical output. A different plan is unsupported by this checker.

The model treats the interface and configuration as unit, takes resolved
sites and operand actions as given and observes a finite action result.
A model limit is just a distinguishable result here. This example supplies
no theorem about infinite native executions, arbitrary typing, output
bytes or production Rust. The boundary lemmas are classified as supporting
results and do not close any [language obligations](translation-coverage.md).

## Typed instance

[Core 2](translation-typed.md) replaces the unit interface with a typed
signature, validates callers and compares complete observations including
divergence. It proves translation availability and static rejection for
the same builder. The earlier example remains useful for its arbitrary
operand actions and its separate certificate checker.

[Core 3](translation-flow.md) adds typed statement regions. The model builder
produces a valid target on every accepted region. The machines agree at
each step, including the pending continuations, live generations and event
history. The result covers independently edited subtrees and infinite loop
execution within the documented grammar.

[Core 4](translation-extensions.md) extends the same contract to mixed
regions. Separate judgments cover active static gates and their diagnostics.
The rule and case links describe the scope of the extension projections.

## How to use the inventory

Run `python3 tools/check_semantics.py --rule index-sequence` to see the
primary role, source groups, review assumptions, case IDs and restrictions
next to each rule's scoped obligations. The old numeric `stage` field refers
to the [original assignments](translation-completion.md). Use `--json` for
all assignments, the original six assumption families, packet coverage,
profiles and SDK revision. For a case, inspect each candidate rule and
its actual context. Use `python3 tools/translation_scope.py --case operator/power`
to see why it applies.

The table below is a conservative review inventory, not an extraction of
the logical premises of every Lean theorem. Use the [model review](translation-model.md)
for individual proof restrictions. Common specification and logic premises
apply throughout. Native claims also depend on the selected toolchain,
platform and applicable external contracts. Production claims cross input,
implementation and delivery boundaries even when a rule has no direct
links to those modules. Evidence assumptions apply when relying on those
tools. The typed theorem itself must never assume that handwritten Rust or
a certificate already implements the rule being proved.

- **Input** identifies facts supplied to the typed core. Still prove how a
  selected binding is used, where an omitted argument executes and what
  names survive specialization. Selection alone cannot grant correctness.
- **Core** identifies behavior to prove. Host computations, helper effects
  and storage require independent specifications even while their native
  implementations remain trusted.
- **Static** identifies required checks and permissions. Prove preservation
  of their consequences and separately prove enforcement and diagnostics.
- **Delivery** connects the logical target to the consumer, including
  evidence neutrality, cache reuse, resources and adapted SDK inputs.
- **Companion** covers editing, migration and advisory vet results, which
  have their own judgments. Compulsory checks and annotation erasure still
  apply. Correct translation alone makes no memory-safety claim.

### Frontend packet boundary

Every field in the native `Info` and `Output` records is inventoried. The
frame and metadata sets identify the node projection and non-default
extensions. The file projection reads selected payloads. Positions are
checked separately. File selection and the remaining fields require
independent checks. Listing a field does not prove faithful decoding.
The [grammar audit](grammar-audit/README.md) remains open. Type assertion
modes, by-pointer parameters, subtype fields and partial statements must
change a comparison when active, even where no source derivation exists.

### Changes that require review

Use the [review procedure](translation-review.md) and keep changes to
assumptions explicit. Check the rule, case, source group, wire field and
retirement condition. A changed assumption needs a fresh review of the
affected claims. Retire a temporary premise only with proof of the same
claim on the same domain. Regenerate the readable tables with
`python3 tools/check_semantics.py --write` after reviewing the pins. The
writer cannot bless a source change or award coverage.

<!-- Core 1 inventory from translation-boundary.json -->

## Reviewed inventory

94 rules, 626 scoped obligations, 333 cases and 66 implementation groups.
Each obligation inherits its rule’s review path. Each case combines the paths of all
applicable rules. These assignments confer no proof credit. See the
[machine-readable ledger](translation-boundary.json) for the group mapping.

### Specification

| ID | Assumption | How to challenge it | Retirement or retained boundary |
| --- | --- | --- | --- |
| `intent` | The rule judgments, defined inputs, interface and observations capture the intended Thor dialect and inherited Odin behavior. | Compare language changes with the rule and case inventories. Review separating examples and rejection conditions. | Keep independent design review. Prove a complete classification of the normative rules and all interactions. |

### External

| ID | Assumption | How to challenge it | Retirement or retained boundary |
| --- | --- | --- | --- |
| `logic` | The Lean kernel and admitted foundations (propext, Classical.choice and Quot.sound) are sound. | Rebuild the modules and check transitive axiom dependencies with tools/check_vet_proof.py. | Retain the kernel and published foundations. Recheck proofs with the selected toolchain. |
| `toolchain` | The selected Rust and Odin toolchains, dependencies, macros, derives and build settings meet their documented contracts. | Pin the SDK and Cargo inputs. Review expansion, feature selection, target layout and generated source comparisons. | Retain toolchain execution. Prove Thor-specific build choices, embedded inputs and generated decisions separately. |
| `platform` | The platform supplies the specified arithmetic, memory model, file operations and scheduling guarantees. Required resources are available. | Record architecture, limits and host and target separately. Run checked, assertion-disabled and unchecked profiles. | Retain explicit environmental preconditions. Include permitted file histories, scheduling and failures in the model. |
| `native` | Inherited Odin operations, SDK and foreign implementations obey their stated type, layout, effect, ownership and progress contracts. | Check the pinned SDK vocabulary and signatures. Require an applicable contract at each external call. | Publish external contracts. Prove all adaptations, argument preparation and Thor-owned helper implementations. |

### Temporary

| ID | Assumption | How to challenge it | Retirement or retained boundary |
| --- | --- | --- | --- |
| `selection` | The request fixes source and dependency bytes, paths, dialect, roots, flags, modes, build tags, SDK and active declarations correctly. | Compare package discovery and selection across direct files, imports, conditional declarations and changed targets. | Derive the exact active graph and inputs from each request, including absence and filesystem choices. |
| `syntax` | The native frontend preserves every relevant token, edit, feature payload, span, role, flag and ordered child through export and decoding. | Audit the packet fields below. Replay the grammar witnesses and mutate flags, roles and offsets. | Complete the source grammar and establish parser, packet, reader and cache correspondence for all valid inputs. |
| `binding` | Every use, label, capture, overload, default and specialization refers to the correct declaration in the original context. | Vary shadowing, reassignments, imports, callback signatures, generic arguments and declaration order. | Prove complete resolution and call selection from source and link the native resolver on every path. |
| `types` | Typed inputs carry correct types, representation, width, alignment, calling convention, permissions, effects, places and contracts. | Compare resolved facts against the selected SDK. Vary layout, aliasing, permissions and conversions independently. | Derive all typing and static facts independently from declarations and prove each fact consumed downstream. |
| `static` | The native checker enforces required errors at the right phase and location. It never supplies safety facts just because vet succeeded. | Run positive and negative static checks under each checking policy, including callers, inactive code and saved diagnostics. | Prove required rejection against source judgments and the actual build result, and valid-input availability separately. |
| `host` | Host evaluation uses the right configuration and inputs. Mandatory computations terminate under the source preconditions. | Compare host and target, required and optional evaluation, resource reads and reconstructed values across modes. | Keep the explicit termination precondition. Prove scheduling, specialization, host effects, conversion and reconstruction. |
| `runtime` | The generated and bundled Thor helpers implement their specified effects, layouts, cleanup, allocation and failure behavior. | Check actual helper bodies, selected imports, identity and cleanup. Exercise allocation and failure paths. | Prove each Thor-owned helper against its interface, including generated specializations and exceptional exits. |
| `workers` | Worker creation, scheduling, sharing, join, cancellation and cleanup obey the declared contracts and progress policy. | Compare all admitted outcomes, including launch failure and partial completion. Vary worker order and shared storage. | Prove refinement for every permitted schedule under the named external progress assumptions. |
| `dispatch` | Production Rust chooses the appropriate proved plan and supplies all its premises and operands with the correct identities. | Check generated decisions against Lean. Alter order, repeated operands, capture, destinations and helper arguments. | Prove native dispatch coverage and the interpreter link or validate the exact resulting plan with a proved checker. |
| `printing` | Printed Odin parses, resolves and type-checks as the intended target. Names, unchanged spans, generated helpers and maps correspond. | Reparse emitted files. Mutate generated names, edits, source locations, unclaimed text and unchanged references. | Prove reading and printing on the entire target subset, including hygiene, private storage and cross-file links. |
| `cache` | Parsing, lookup, host and build cache reuse are observationally equivalent to fresh work on the selected snapshot. | Compare cold and warm observations while changing dependencies, flags, tool identities, outputs and prior histories. | Prove freshness, invalidation and replay over all admitted histories, including interrupted writes and concurrent access. |
| `delivery` | The actual command delivers exactly the intended files, resources, paths, maps, options and collection roots to the consumer. | Compare manifests and bytes at handoff. Vary path aliases, cache hits, output order and missing or extra files. | Prove actual filesystem, entry point and handoff correspondence for every supported request and command. |

### Evidence

| ID | Assumption | How to challenge it | Retirement or retained boundary |
| --- | --- | --- | --- |
| `adapter` | Independent readers, evidence extraction, serialization and replay retain the distinctions needed by the credited proof. | Mutate individual input and output facts. Require unsupported for unmodeled forms and reject inconsistent evidence. | Prove faithful readers and checker soundness over the exact artifacts or replace the evidence path with direct proofs. |
| `audit` | The review tools, test drivers, inventories and generated reports faithfully identify their declared scope and proof dependencies. | Check for missing assignments, changed inputs, duplicate IDs, stale goals and unsupported paths. Run negative tests. | Derive coverage from the specified language and implementation. Retain independent audit of the specification. |

### Rule assignments

**Input (8)**

[program-selection](../language-rules.md#program-selection), [names-scope](../language-rules.md#names-scope), [names-import](../language-rules.md#names-import), [names-using](../language-rules.md#names-using), [call-default](../language-rules.md#call-default), [call-type](../language-rules.md#call-type), [call-query](../language-rules.md#call-query), [fn-specialize](../language-rules.md#fn-specialize)

**Core (59)**

[program-odin](../language-rules.md#program-odin), [eval-order](../language-rules.md#eval-order), [eval-choice](../language-rules.md#eval-choice), [eval-exit](../language-rules.md#eval-exit), [eval-defer](../language-rules.md#eval-defer), [eval-trap](../language-rules.md#eval-trap), [switch-result](../language-rules.md#switch-result), [switch-skip](../language-rules.md#switch-skip), [switch-compare](../language-rules.md#switch-compare), [optional-panic](../language-rules.md#optional-panic), [optional-list](../language-rules.md#optional-list), [optional-return](../language-rules.md#optional-return), [binding-immutable](../language-rules.md#binding-immutable), [expr-array](../language-rules.md#expr-array), [expr-membership](../language-rules.md#expr-membership), [expr-interval](../language-rules.md#expr-interval), [expr-ternary](../language-rules.md#expr-ternary), [expr-repeat](../language-rules.md#expr-repeat), [expr-concat](../language-rules.md#expr-concat), [expr-power](../language-rules.md#expr-power), [expr-struct](../language-rules.md#expr-struct), [loop-typed](../language-rules.md#loop-typed), [index-sequence](../language-rules.md#index-sequence), [index-view](../language-rules.md#index-view), [format-fields](../language-rules.md#format-fields), [collection-build](../language-rules.md#collection-build), [collection-set](../language-rules.md#collection-set), [expr-extrema](../language-rules.md#expr-extrema), [call-site](../language-rules.md#call-site), [fn-tail](../language-rules.md#fn-tail), [fn-callback](../language-rules.md#fn-callback), [number-big](../language-rules.md#number-big), [emit-readonly](../language-rules.md#emit-readonly), [emit-private](../language-rules.md#emit-private), [emit-conversion](../language-rules.md#emit-conversion), [emit-assignment](../language-rules.md#emit-assignment), [storage-generation](../language-rules.md#storage-generation), [storage-access](../language-rules.md#storage-access), [storage-clean](../language-rules.md#storage-clean), [format-life](../language-rules.md#format-life), [fn-input](../language-rules.md#fn-input), [fn-result](../language-rules.md#fn-result), [fn-named](../language-rules.md#fn-named), [scope-owner](../language-rules.md#scope-owner), [format-helpers](../language-rules.md#format-helpers), [basic-import](../language-rules.md#basic-import), [basic-map](../language-rules.md#basic-map), [basic-pmap](../language-rules.md#basic-pmap), [basic-sort](../language-rules.md#basic-sort), [basic-arena](../language-rules.md#basic-arena), [basic-clone](../language-rules.md#basic-clone), [basic-hash](../language-rules.md#basic-hash), [basic-zip](../language-rules.md#basic-zip), [basic-reduce](../language-rules.md#basic-reduce), [phase-run](../language-rules.md#phase-run), [phase-policy](../language-rules.md#phase-policy), [phase-switch](../language-rules.md#phase-switch), [names-location](../language-rules.md#names-location), [emit-tracing](../language-rules.md#emit-tracing)

**Static (19)**

[binding-slice](../language-rules.md#binding-slice), [expr-constraint](../language-rules.md#expr-constraint), [contract-check](../language-rules.md#contract-check), [contract-read](../language-rules.md#contract-read), [contract-write](../language-rules.md#contract-write), [contract-exclusive](../language-rules.md#contract-exclusive), [contract-consume](../language-rules.md#contract-consume), [contract-take](../language-rules.md#contract-take), [contract-owns](../language-rules.md#contract-owns), [contract-drain](../language-rules.md#contract-drain), [contract-return-view](../language-rules.md#contract-return-view), [contract-return-owned](../language-rules.md#contract-return-owned), [contract-guard](../language-rules.md#contract-guard), [contract-worker](../language-rules.md#contract-worker), [contract-shared](../language-rules.md#contract-shared), [attr-no-alloc](../language-rules.md#attr-no-alloc), [emit-policy](../language-rules.md#emit-policy), [attr-unused](../language-rules.md#attr-unused), [tool-errors](../language-rules.md#tool-errors)

**Delivery (4)**

[emit-resources](../language-rules.md#emit-resources), [emit-sdk](../language-rules.md#emit-sdk), [emit-certificate](../language-rules.md#emit-certificate), [phase-cache](../language-rules.md#phase-cache)

**Companion (4)**

[program-migration](../language-rules.md#program-migration), [attr-ignore](../language-rules.md#attr-ignore), [vet-verdict](../language-rules.md#vet-verdict), [vet-edit](../language-rules.md#vet-edit)
