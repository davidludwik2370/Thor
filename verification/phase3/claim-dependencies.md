# B2–B6 — dependencies of the shipped compiler statement

[Final.Claim](P3FinalClaim.lean) takes a source interpretation and a
station that describes the toolchain and execution environment. B3 defines
both for the same installation. The [tracker](step-b-progress.md) separates
this definition work from specializing the statement and proving it.

## B3 result

For a fixed `i : Final.Installation`, [sourceFor i](P3FinalStation.lean)
uses only the inherited primitive operations of the installed toolchain.
[reviewedSource](P3FinalSource.lean) relates the request and original
files to a source fault or a typed program. Its witnesses belong inside
the relation. The caller supplies no parse, derivation or promise of
compiler success. [reviewedStation i](P3FinalStation.lean) constructs the
other input independently from the site, tools and machine.

| Source binding | Definition used by the reader |
| --- | --- |
| S1 | [Original files](P3FinalFiles.lean) and [physical and preliminary errors](P3FinalDiagnostics.lean) |
| S2 | [Scopes, active declarations and policies](P3FinalScopes.lean) and [reachable instances](P3FinalLink.lean) |
| S3 | [Written syntax](P3FinalWritten.lean), [operands](P3FinalOperands.lean), [typed forms](P3FinalSyntax.lean), [signatures](P3FinalSignatures.lean), [headers](P3FinalHeaders.lean), [candidates](P3FinalTrials.lean) and [callbacks](P3FinalCallbacks.lean) |
| S4 | [Static context](P3FinalStatic.lean) and [schedule](P3FinalSchedule.lean) |
| S5 | [Type layouts, native operations and services](P3FinalValues.lean) |
| S6 | [Activations](P3FinalActivations.lean), [execution](P3FinalExecution.lean), [storage](P3FinalStorage.lean) and [links](P3FinalLink.lean) |
| S7 | [Process, test and library entry](P3FinalEntry.lean) |
| S8 | [Primary and related diagnostics](P3FinalDiagnostics.lean) |

[Odin reading and invocation](P3FinalOdin.lean) use the same transaction,
including dependency reads. A missing service is distinct from native
rejection. The [platform](P3FinalPlatform.lean) supplies machine operations.
The station derives observations from steps, selections, snapshots, tool
replies, process handoff, stdout and the final disk. The specification
uses the set of permitted static traces when comparing readings. A
failed static assertion has its own source cause and is omitted from the
runtime body. An ordinary assertion stays in the runtime body.

**Trust boundary.** The installation still needs an independent
interpretation of the intended toolchain, ABI and machine operations.
The type of `Installation` alone cannot guarantee that an arbitrary
implementation supplies those faithfully. B5 [audited](claim-audit.md)
those assumptions and the source domain. C must still establish source
coverage, fidelity of observation of the reviewed compiler and all
command guarantees. No correctness result follows from type-checking
these definitions.

## B4 result

[`Shipped i`](P3FinalShipped.lean) fixes both inputs of `Claim` at the
same `i` under the [external assumptions](../../docs/validation/translation-boundary.md#external).
The installation is a free parameter of the proposition. Its site fixes
equipment and support, its tools supply inherited operations, Odin and
Cargo, and its machine supplies execution and OS operations. The choice
of source reading, compiler revision, proof of coverage and successful
compilation are outside the caller's control.

The [binding check](claim-bindings.lean.in) compares the Lean definition
directly with `Claim (sourceFor i) (reviewedStation i)`. Merely reaching
these names would also allow an additional hypothesis or a separately
chosen installation. The draft leaves the 17 proposition fields open.
Only the structural check uses local projections to rehearse their types.

## B5 result

The [audit](claim-audit.md) separates gaps in source interpretation from
observed compiler failures. [Endpoint](P3FinalClaim.lean) extends the
station with a shared provision check. The host kit and selected tool
alone did not expose the runtime paths or available resource budget.
The baseline now needs an installed backend root and a qualifying service
policy. This policy receives no project, command action, compiler result,
cache, external choice or schedule. The same condition applies to source
coverage and command correctness. Adequacy is still an external obligation.

At B5 the check covers 47 records and 6,402 reachable declarations in
208 modules. The installation check covers 13 further records.
[Audit controls](P3FinalAuditCases.lean) pin the types of the specialized
entry and command obligations. The draft still has 17 open proofs.

## B6 result

The [definition repairs](claim-repairs.md) extend the source rules under
the same public statement. The [inventory](claim-inventory.lean.in) and
[binding checks](claim-bindings.lean.in) now require the new rules to be
reachable. B6 covers 47 records and 6,459 declarations in 208 modules,
plus the same 13 installation and inherited records. This measures the
dependency graph. It does not measure semantic coverage.

## What is already fixed

| Input or observation | Existing definition | What remains outside that definition |
| --- | --- | --- |
| Supported request | [Scope.Entry](P3Scope.lean), [Origins.prepare and Prepared.settings](P3Input.lean), [Physical.effective](P3Physical.lean) | The support policy for an installation. Entry requires readable roots and a finite store. Parsing and compiler success are absent from its premises. |
| Selected trees | [Syntax.Project](P3Syntax.lean), [Frontend.select and packet](P3Frontend.lean) | Mapping exact source packets to declarations and typed operations. A failed walk or parse alone cannot justify rejection. |
| Program meaning | [Specification](P3GeneralSpecOutcomes.lean), [accepted](P3GeneralSpecProgram.lean), [principal and meaning](P3GeneralSpecComposition.lean) | The concrete inputs to these relations, identified below. No second evaluator is required. |
| Verdict of the reference | [Result, Settled, book, Agrees and Coverage](P3FinalClaim.lean) | C must establish totality, grounding, classification, mandatory rejection, agreement and the literal controls. The choice of representative cannot hide a conflicting reading. |
| Compiler identity and execution | [revision.py](revision.py), [Native.initial, executable and evaluate](P3Native.lean), [Client.Exit](P3Client.lean) | The actual meaning of constructing and running the tool on these inputs. The reviewed set contains 380 files. The Lean model consumes their literal contents. |
| Translation and diagnostics | [Correct.valid, invalid and rejected](P3Standard.lean), [Odin.direct](P3Odin.lean) | The external Odin meaning of the exact files and command. Direct generation permits required collection paths. A later repair cannot establish standalone success. Invalid intermediate output is governed by Refusal. |
| Ordinary commands | [Build, Run and Delivered](P3Standard.lean), [Request, Waits and Vetted](P3Client.lean), [Sound](P3Verdicts.lean), [replay](P3VetReplay.lean) | The actual linked bytes, child execution and parent continuation. Vet may report undetermined. A safe verdict needs the source memory property. An unsafe one needs a matching trace. |
| Edits and controls | [Editing.Policy, Literal.Rule and Correct](P3Standard.lean) | C proves preservation across configurations, stability of repeat application, and the positive and negative controls. No new definition of command success is needed. |

## Source binding requirements

These rows partition the work by the information the reader must supply.
Use the same declaration keys, typed bodies, constants and runtime state
throughout. The right column gives a way to catch an inadequate definition
in B5. The examples are review checks, never domain restrictions.

| Binding | Minimum needed in B3 | Discriminating check |
| --- | --- | --- |
| S1. Source identity and early errors | Bind `Reading.early` to positive import, syntax or other pre-elaboration faults in original bytes. Bind `Project.trees`, `Basis.settings` and `file` to that same request, including overlays, migration and dialect. | A real span on a correct line cannot justify an invented fault. An incomplete reader gives no judgment. |
| S2. Declarations and scope | Derive `Program.source`, `tasks`, `files`, `policies`, `references` and [NamesAt](P3GeneralSpecSurface.lean) from the selected declarations. Reuse [name selection](P3GeneralNameRules.lean). Account for imports, shadowing, promoted paths, captures, hooks and inactive branches. | Removing an unused active declaration or replacing a shadowed name changes the reading. |
| S3. Typed syntax and calls | Relate each procedure and task tree to its written children, roles, result slots and source positions. Bind [Selection.Input](P3GeneralSpecSelection.lean), [CallsAt](P3GeneralSpecApplications.lean), defaults, overload sets, generic dimensions, callbacks and specialization keys. Reuse [Derivation](P3GeneralSpecKernel.lean) for composition. | A correct span with the wrong operator, swapped operands, omitted rival overload or omitted default must fail. |
| S4. Static inputs | Bind the phase configuration to the command, target and host. Derive dependency paths, task order constraints, constants, captures, known slots and host choices. Reuse [Scheduled](P3GeneralSpecProgram.lean) and [Phases.decision](P3GeneralSpecPhases.lean). | An excluded task cannot supply a value. Only a selected, nonterminating static computation can justify static divergence. |
| S5. Values and services | Fix `Basis.machine`, `scalars`, `tests`, `text`, `containers`, `builders`, `installed` and `odin` for the actual types and environment. Bind storage, conversions, exact numbers, bounds, formatting, iteration and library identities. Reuse the [operation clauses](P3GeneralSpecComposition.lean). | A local procedure with the same name as a library operation cannot inherit its behavior. An arbitrary Thor subtree cannot be an Odin primitive. |
| S6. Shared program and ownership | Bind [Effects.Model](P3GeneralSpecEffects.lean), links, permissions, callable bodies, entry environments, scratch, publication and close in [EntryOps](P3GeneralSpecEntry.lean). Derive [Stack.Data](P3GeneralCallScope.lean) paths, operands, outputs and flags from those activations. Reuse [contract](P3GeneralSpecContracts.lean) and function judgments. | Changing the owner, callback target or returned success flag cannot leave an unrelated contract witness in force. |
| S7. Entry and public identity | Derive `main`, exports, public names, callable types and legal entry contexts for each command. Retain actual initialization and finalization order. | A library without a process entry must not acquire a fictitious main. A bad caller argument pack cannot qualify solely by export name. |
| S8. Diagnostic policy | Fix the source order and selection of primary and related causes, including faults before typed trees exist. Use [FailureOf](P3GeneralSpecOutcomes.lean) for the applicable modeled faults. | A reader cannot suppress all mandatory faults. The B1 fault field requires a rejection, not enumeration of every simultaneous error. |

### B2 review questions for the B5 audit

See the [B5 findings](claim-audit.md#scope-and-ordering-checks-from-b2).

- [Forms.origin](P3GeneralSpecForms.lean) checks the site range order,
  dialect and rule family. [Grounded](P3FinalClaim.lean) checks packets.
  Neither equates the bytes of a given expression with its typed tree.
  Check that the written syntax enforces this connection and that each
  fault requires a positive violation of a rule.
- [Lifecycle and start](P3GeneralSpecEntry.lean) distinguish process,
  library and test entry. Recheck `-no-entry-point` and `-build-mode:static`
  outside `Client.ordinary`, including caller arguments and initial state.
- [Behavior](P3GeneralSpecProgram.lean) records a static log per derivation.
  Check that [agreement](P3FinalClaim.lean) permits every legitimate
  schedule and excludes choices introduced only by the compiler.
- The phase environment contains [Effects.Linked](P3GeneralSpecEffects.lean)
  as a proof field. Missing facts needed to build a typed record cannot
  make an invalid input disappear. Separate the earlier fault rule where
  that record genuinely cannot yet exist.

## Installation requirements

Use [Station.site](P3Station.lean) and [System.install](P3Provision.lean)
with the [B5 provision check](#b5-result). Only the four enduring assumptions in the
[trust review](../../docs/validation/translation-boundary.md) carry over.
The Lean foundations, toolchains, platform and specified inherited operations
are external. Thor's choices and the behavior of its own code remain in scope.

| Station fields | Trusted operation or environmental fact | Required binding |
| --- | --- | --- |
| `depot` | Available host, SDK, dependency files, tools and adequate service of finite work | Fix the site and the availability, collection and extra-profile predicates independently of project success. Reuse [family and equipment](P3Installation.lean). |
| `read`, `compiler` | Selected Odin's semantics and process behavior on actual files | Derive both views from the same tool identity, platform, command, dependencies and snapshot. Distinguish native rejection from unavailable service. Thor flags, generated helpers and edits stay accountable. |
| `rust` | Rust build toolchain and declared dependency contracts | Bind the exact kit, [build arguments](P3Native.lean) and revision to the actual compiler artifact. No precondition that it builds successfully. |
| `State`, `start`, `step` | Machine and OS operations on that artifact, files, memory and permitted schedules | Bind actual execution to observed instructions, including cache replies, analysis, host work, selected files, writes, errors and transfers. Reuse [Driver.drive](P3Station.lean) and [Kernel.instruction](P3ProcessHost.lean). A callback returning a desired Thor trace is insufficient. |
| `engine`, `parent` | Execution of linked bytes and OS exit notifications | Bind the child load and transitions and the actual parent's continuation after handoff. Reuse [Engine.runs and Parent.Outcome](P3Process.lean). Thor must forward the child's outcome. |

The same native value and layout facts must feed S5 and the external tool
interpretation. Trusted contracts must specify those facts independently.
A generic platform parameter constrained by such contracts is reasonable.
An assumption that Thor already preserves behavior would be circular.

## What can wait for C

Keep the 17 proof fields as holes in the draft. Prove that all necessary
readings exist, agree and cover the original domain, and that the actual
compiler satisfies the observations. Internal evidence such as positive
pointer width, faithful layouts, unique type encodings, callback inverses
and linked effects is also propositional. A relation may quantify over
evidence with those exact types. Its associated data and predicates must
already have definitions. In particular a function returning `Prop` can
still choose an arbitrary language rule.

The earlier interpreter, per-pass plans, binder, planner, frontend adapter,
codec and certificate proofs can provide witnesses later. They are absent
from the public statement's required inputs. The [old reader](P3GeneralSourceCommands.lean)
explicitly allows gaps. Use it for cross-checks. Neither completing it
nor enumerating example combinations belongs to B.

## Reproduce the inventory

The [B2 inventory](claim-inventory.lean.in) starts at `Final.Claim`.
The [binding check](claim-bindings.lean.in) imports that inventory and the
two input definitions. With checked Lean dependencies on an absolute
`LEAN_PATH`, run both from the repository root.

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -f "$work/P3ClaimInventory.lean" "$work/P3ClaimInventory.olean" && rmdir "$work"' EXIT
  cp verification/phase3/claim-inventory.lean.in "$work/P3ClaimInventory.lean"
  (cd "$work" && lean -DwarningAsError=true -o P3ClaimInventory.olean P3ClaimInventory.lean)
  LEAN_PATH="$work:$LEAN_PATH" lean -DwarningAsError=true --stdin < verification/phase3/claim-bindings.lean.in
)
```

At B3 the B2 check reached 6,388 declarations in 208 modules, including
constructors and auxiliaries. Its 44 records have 278 fields, including
33 proof fields. The B3 check covers 13 installation and inherited records
and checks required and forbidden dependency paths. Changing a proof
field to data in the inventory or demanding that direct reading invoke
the compiler failed the check. Reachability cannot show that an operation
has the right meaning or affects execution.
For a complete name list, append this query to the same Lean input.

```lean
run_meta do
  let env ← Lean.getEnv
  let names ← ClaimInventory.dependencies env ``Production.Standard.Final.Claim
  for n in names.toList do
    if let some i := env.getModuleIdxFor? n then IO.println s!"{env.header.moduleNames[i.toNat]!} {n}"
```
