# B10.1 — what the production theorem may assume

Fix [ReferenceRules](../P3FinalStatement.lean) before choosing the observer.
Use the same rules for the [user guarantee](UserGuarantee.lean) and the
production statement. This inventory authorizes no new axioms. The [binding](../b10/ProductionBinding.lean) now constructs those inputs
from host and language primitives. The [audit](../b10/README.md) distinguishes
that construction from selecting the actual primitive interpretations.

## Inputs to the statement

| Input | Permitted external facts | What stays on Thor's side |
| --- | --- | --- |
| [`documented.deployment`](../P3Deployment.lean) | `installed` maps a host kit and tool name to its actual `image`, `collections`, supported `profiles` and `resources`. One `baseline` supplies `width`, `present` and `available` for the default tool. | Match actual bytes, select the tool and paths, resolve the pinned workspace and use each real recipe. An installed runtime says nothing about the correctness of its Thor code. |
| [`documented.rust`](../P3RustOperations.lean) | `Object` and `elaborate` interpret arbitrary Rust script or crate inputs in the kit. `machine` supplies `State`, `visible`, `step` and `required`. `load` initializes a start. `expansion` reads Cargo inputs from a script state. | Prove that Thor's script terminates with one expansion, the right files and entry survive, its application elaborates, and executions are defined on every covered request. A defined fault or infinite execution need not deliver a result. |
| [`documented.odin`](../P3OdinOperations.lean) | `native` supplies inherited operations subject to the split below. `check` reads an Odin job and its dependencies. The same `Object` determines `code` and feeds `produce`. `response` constrains availability and reports at the supplied limits. | Prove correct invocation, acceptance and behavior of the actual files. Standalone output allows required collection paths alone. Missing reads, rejection, link errors and interruptions remain distinct. |

External dependencies, SDKs and foreign operations contribute only their
specified contracts on their defined inputs. Thor must establish the
preconditions. The selection of external rules must be independent of
Thor's revision, success, expected answer and proof evidence. Applying
the rules to the actual source bytes is essential.

### Shared Odin operations

[`Inherited`](../P3FinalSource.lean) uses the selected tool bytes and kit,
profile, target and declared shapes. The original source and Odin job
share this interpretation. A field's presence here does not make the
whole field a trusted external fact.

| Field | Permitted primitive meaning | Thor rule or obligation |
| --- | --- | --- |
| [`abi`](../P3FinalValues.lean) types and values | `atom`, `conversions`, `layout`, `tags`, `field`, `project`, `location`, `locationType`, `split` and `callback` describe native typing and representations for supplied inputs. | Select declarations, fields, conversions, original sites, callback targets and permissions. |
| `abi` operations | Only the native primitives of `machine`, `scalars`, `containers`, `text`, `tests`, `strict`, `buffer` and `sorter` on supplied operands. | Derive operand order, relative indexing, comprehension loops, interpolation, ownership and cleanup. A [native sort schedule](../P3GeneralSpecSorted.lean) does not justify the caller's copy or comparator. |
| [`abi` catalogues](../P3GeneralSpecSurface.lean) | Identity and contracts of actual external declarations. | Bind `service`, `sort` and `form` by declaration and origin. Prove Thor library behavior even if the package is preinstalled. |
| [`memory`](../P3FinalStorage.lean) | `pointerBytes`, `decode`, `address` and primitive storage reservation in `reserve`. | Define `scratch`, `publish` and `close` against the [source return rule](../P3GeneralSpecEntry.lean). Prove that generated code preserves values and ownership through cleanup. |
| [`entry`](../P3FinalEntry.lean) | Native `display`, `layout`, `arguments` and test harness primitives `testType`, `testInput`, `testClose`. | Select the entry, exported names and tests, check signatures and preserve their behavior. |

For mixed fields the [source adapter](../b10/InheritedOdin.lean) fixes
the Thor-specific rules separately from the shipped implementation. C proves correspondence.
For example, replacing the body of a Thor library helper must leave the
external rules unchanged and can invalidate the proof of its behavior.

## Conditions on invocations and providers

* Cover every [fair compiler schedule](../P3Fair.lean) and
  [readable entry](../P3Scope.lean) in the equipped profile, including
  overlays, warm histories and invalid input. Ordinary commands share
  [installation support](../P3Installation.lean). Missing imports can
  require diagnostics. No search limit, cache result or successful parse
  filters the domain. Required source-level compile-time work must
  terminate for delivery. Thor must still classify divergent work.
* For every physical provider use exactly [`Contracts.Laws`](../P3ExternalContracts.lean).
  `installation` fixes the site and `inherited` fixes selected native
  operations. `cargo` owes an image **if** the workspace resolves.
  `loader` forbids substitution on successful loads. `rust` requires
  loading, progress and faithful traces **if** resolution, defined
  semantics and a built image are established. `odin` matches the
  independent reading and service on identical requests and files.
  [Realization](../P3ExternalExecution.lean) requires an execution, only
  permitted outcomes and every required choice. No law promises that
  Thor picks the right inputs or leaves the right files at exit.

## What C must supply

Retain the [existing ledger](obligations.json) in full. One prefix-only
[`observer`](../P3RevisionObserver.lean) must work across all four recipes
and all providers. For each recipe prove the three `live.*` obligations
**before** assuming any provider satisfies the laws. For every conforming
provider prove the seven [`link.*`](../P3RevisionLink.lean) obligations,
`ordinaryDomain`, six `coverage.*` and eleven `commands.*`. These include
both build and edit delivery at physical exit, mandatory errors, vet
verdicts and traces, and edit preservation across configurations.

The [worksheet](../production-theorem.lean.in) therefore keeps one witness
and 28 proofs. Neither a freely chosen interpretation nor a premise that
an emitted program agrees with its source can discharge a slot.
