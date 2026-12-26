# Step 1 — minimal compositional language specification

Run `python3 -m verification.phase3.source_progress` from the repository.
The [roadmap](../../docs/validation/translation-phase3.md#step-1--source-interpretation)
defines the boundary. This is an estimate of specification coverage.
It says nothing about compiler correctness or how many programs compile.
Track the subsequent theorem statement in the [Step B tracker](step-b-progress.md).

Start from abstract Thor constructs in their lexical context, with the
actual language settings. Define the judgment relating them to their
meanings. A rule may be relational, mutually recursive or noncomputable.
Include static checks, ordering, effects and rejection wherever the language
constrains them. Use the pinned Odin rule at a named inherited operation.
A rule that accepts an arbitrary Thor result as an input stays open.

## Review boundary

The [program judgment](P3GeneralSpecOutcomes.lean) connects the
[static and runtime rules](P3GeneralSpecProgram.lean) to the
[recursive clauses](P3GeneralSpecComposition.lean). Read the score as
coverage of decisions at that abstract boundary. A full score still
leaves correspondence with concrete programs and emitted Odin open.

## Inventory

Each of the [38 families](semantic-review.md#language) and six shared areas
has two equally counted questions. The count measures decisions recorded
in Lean, not lines of code, examples or elapsed effort.

1. **Local rule.** Given the immediate inputs, what does this construct
   mean, including its side conditions and allowed outcomes?
2. **Composition.** Which enclosing rule, environment or children supply
   those inputs and consume the result, including effects and failure?
   Count a shared gap only once. A family may use a shared interface
   while the common implementation of that judgment is still open.

Each filled cell cites a representative Lean definition as
`Module.name` in `P3Module.lean`. Follow the family review for related
rules. The script checks references and accounting. The judgments of
adequacy are manual and provisional. Reopen a cell when a missing case
changes its meaning. Review citations at the level of definitions, even
when they occur in a reader module. An unsupported executable input
alone neither earns credit nor opens a specification gap.

An open cell has a planning range in active minutes. S means 15–30
to reconcile an existing rule, M means 30–60 to add a missing relation,
L means 60–120 to connect several shared definitions. These are initial
estimates, including local typechecking. Split or re-estimate substantial
gaps if needed. A row with an open cell names the remaining decision.

| Area | Local rule | Composition | Meaning or outstanding definition |
| --- | --- | --- | --- |
| +forms | GeneralTree.Tree | GeneralSpecForms.formed | Use one occurrence tree for all registered source families. Derive the producing file, instance path, grouping, operand roles and indexed implicit operations. The principal clauses are shared through +composition. |
| +scope | GeneralScopes.slot | GeneralNameRules.selects | Resolve original names in the defining scope and distinguish activation slots. |
| +types | GeneralTypes.Signature | GeneralSpecContexts.Fits | Propagate expected types and masks down the same tree, including named actuals, array hints, unpacked yields and optional defaults. Check each conversion back up at its original port. |
| +state | GeneralControl.State | GeneralControl.step | Propagate stores, continuations and exits through one transition relation. |
| +composition | GeneralSpecKernel.Derivation | GeneralSpecComposition.meaning | One derivation checks the occurrence, lexical frame, demand, conversion and principal operation on the very same children. The closed clauses use a common project for calls, phase selection and contracts. |
| +program | GeneralSpecProgram.accepted | GeneralSpecOutcomes.Specification | Compute earlier static values and guards. Link the active procedures, hooks, entry points, checks and contracts to the same table. Separate process observations, explicit rejection and compile-time divergence. |
| requests | GeneralRequestKey.project | GeneralCatalog.active | File conditions and source settings determine which declarations participate. |
| migration | GeneralMigration.Preserved | GeneralFileRules.atSite | Keep original names, dialect and bounds policy at the defining occurrence. |
| native | GeneralMixedRule.route | GeneralDialect.select | Use the inherited operation only where the dialect and source constructor select it. |
| arithmetic | GeneralArithmetic.binary | GeneralSpecOperators.select | Select constant sequences, power, exact, record, set or native operations from operand identities and context. Shape and paired constrain field and scalar conversions. |
| expressions | GeneralExact.copy | GeneralSpecNumbers.plan | Use result provenance and the consumer to choose transfer, observation or copy. Pending and observing delimit cleanup and protect each value before later effects. |
| selection | GeneralChoice.dispatch | GeneralChoice.deliver | Evaluate the chosen result pack and honor discarded positions. |
| choice | GeneralOrder.branch | GeneralSpecBranches.stopsAt | Propagate control through the chosen arms, loop exits and cleanup. Distinguish returning arms from a caught break or a fall through the last arm. |
| promotion | GeneralUsing.paths | GeneralUsing.select | Select a unique path from the receiver and reject ambiguous promotion. |
| iteration | GeneralIteration.visit | GeneralSpecVisits.traversal | Resolve collection shape and permissions, capture once, narrow only actual visits and use native loop exits with the appropriate live or saved backing and extent. |
| optional | GeneralOption.success | GeneralSpecBranches.optionalAt | Use the last status to select success, a lazy fallback pack, a trap or an early return. Protect values across a partially evaluated fallback. |
| containers | GeneralGatherContent.insert | GeneralSpecCollections.built | Relate a successful construction to the actual stream of visits, guard effects, spread columns, key replacement and final extent. Distinguish fixed constants from runtime storage. |
| slices | GeneralStorage.cut | GeneralLifetime.AccessPath.current | Preserve range, authority and allocation generation on a borrowed view. |
| places | GeneralPlaceUse.binding | GeneralOrder.assign | Capture destinations before distributing writes and preserve alias identity. |
| bindings | GeneralPermissions.copy | GeneralSpecBindings.declaration | Derive slot types, scope and permissions together. Use the declared results for explicit and implicit returns through delivery and returned. |
| specialization | GeneralFoldInference.derive | GeneralSpecSelection.selects | Derive the complete eligible set from visible members, projections, generic and dimension binders, defaults and ordered constraints. Compare surviving scores and link the unique header by substitution. |
| callback | GeneralCallable.Writes | GeneralOrder.indirect | Select the stored target before argument effects and retain its declared interface. |
| inline-default | GeneralApplication.callback | GeneralSpecDefaults.atCall | Check resolved captures and derive the instance from the declaration prefix. Only omission demands the specialized body. |
| result-query | GeneralApplication.fields | GeneralSourceQueryFaults.decideQuery | Inspect the selected signature without executing an argument. |
| dependent-type | GeneralApplication.supply | GeneralSourceOrdered.dependentChoice | Use only the preceding bindings for an omitted type slot. |
| application | GeneralApplication.reorder | GeneralSpecApplications.staticSlots | Keep written argument order. Derive static slots from the converted producer and erase only the appropriate slots before the ordinary call. |
| ownership | GeneralPure.settled | GeneralFunctions.ReturnFrame | Account for named debts after cleanup and for all escaping storage. |
| contracts | ContractFrame.Spec | GeneralSpecContracts.obligations | Bind incoming projections and permission checks before entry. Read destinations and result paths at the matching return after cleanup. Track guards by activation and version, including copies and overwrites. |
| container-contracts | GeneralRowResize.Resize | GeneralSpecCustody.enclosing | Follow whole-owner debts across outer reserves, row replacement, conditional handoff and drains. Only release or a whole outward owner settles a receipt on a normal exit. |
| shared-tickets | TicketPool.Pool.close | TicketPool.Pool.access | Preserve pinning and expiration across handle copies and releases. |
| concurrent-contracts | GeneralWorkerFields.submit | GeneralWorkerFields.complete | Reserve worker loans until the matching completion, including fallback. |
| format | GeneralFormat.evaluate | GeneralFormat.interpolate | Evaluate holes in order and carry temporary lifetime through interpolation. |
| format-library | GeneralFormatCalls.resolve | GeneralFormatDelivery.materialize | Resolve the selected provider with its allocator and delivery policy. |
| library-openings | GeneralNames.expose | GeneralServiceCall.selects | Use the imported declaration identity for library behavior. |
| slice-services | GeneralService.scan | GeneralSpecSorted.meaning | Bind the installed comparator or selected default once, allocate and shallow-copy, then run comparisons on the copy in the pinned Odin order. |
| zip | GeneralService.zip | GeneralZip.view | Limit each borrowed column to the shortest live extent. |
| scoped-arenas | Arena.install | GeneralService.scope | Restore the saved parent when leaving a scoped arena. |
| graph-copy | Graph.relocate | GraphWalk.runAt | Preserve cycles and interior references under one relocation map. |
| parallel-map | GeneralService.packed | GeneralSourcePMapTeam.step | Match named outputs to the corresponding job under scheduling and fallback. |
| library | GeneralService.stream | GeneralService.hash | Use the selected algorithm on logical contents. |
| staging | GeneralStage.schedule | GeneralSpecPhases.resumes | Use one selected specialization, argument projection, effect graph and host process. Commit each reply once. Runtime visits use the retained call or fresh publication from the same reply. |
| compile-choice | GeneralGuards.choose | GeneralSpecProgram.Scheduled | Require earlier dependencies by declaration identity. Evaluate only active tasks and incorporate each selected static log once. |
| failures | GeneralChecking.requires | GeneralChecking.peers | Preserve independent causes while stopping dependent work. |
| effects | GeneralPolicy.Charge | GeneralSpecEffects.required | Follow typed operations, implicit copies, resolved edges and file or declaration promises, including header promotion. Linked and graph include the body and dispatch observations from the same instances. |

## History

The [previous interpretation tracker](source-interpretation-history.md)
is archived. Its 51.4% and 48–69 active hours used different criteria.
No time, points or rate carry over. Start the new clock with a baseline,
then use active seconds from the new goal at meaningful checkpoints.
Record changes in the score due solely to reclassification in Adjustment.
A newly discovered missing case counts as lost credit. Keep a note of
the rule that changed. After at least three intervals the report also
shows an independent pace projection with adjustments excluded. A stall
invalidates the recent projection. Check the remaining estimates at each
checkpoint. Stop at zero open cells after confirming the shared judgment
has no unspecified Thor inputs. No compiler, reader or proof gate applies.

| UTC | Active seconds | Earned | Total | Adjustment | Change |
| --- | ---: | ---: | ---: | ---: | --- |
| 2026-12-23 18:03 | 313 | 73 | 88 | 0 | New specification baseline. Reviewed 38 families and six shared areas. Existing work contributes no measured rate. |
| 2026-12-23 18:16 | 1059 | 75 | 88 | 0 | Typechecked SpecPorts, SpecBindings, SpecDefaults and SpecCases. Linked declaration and return demands and inline default selection to the placed arguments. |
| 2026-12-23 18:22 | 1477 | 77 | 88 | 0 | Typechecked the collection traversal and sorted copy rules with their distinguishing cases. The inherited private loop counter and native sorting schedule stay in Odin. |
| 2026-12-23 18:27 | 1769 | 79 | 88 | 0 | Typechecked the operator, copy and consumer rules. Cases distinguish untyped power from machine and exact power, aggregate copies from direct copies and explicit from bare named returns. |
| 2026-12-23 18:31 | 2018 | 80 | 88 | 0 | Typechecked the nine Spec modules. Checked sole and split assignments, discard positions through a yield, optional expression versus list defaults, and array membership context. |
| 2026-12-23 18:36 | 2279 | 81 | 88 | 0 | Typechecked the selection rule and cases for false versus missing clauses. The new rule uses native operand conversions, with no input winner or rank. The nine tracker tests and file inventory passed. |
| 2026-12-23 18:39 | 2477 | 82 | 88 | 0 | Typechecked the common formation boundary. A vocabulary guard checks the exceptional index routes and all source rule identifiers. Cases check grouping and distinguish failure routes. |
| 2026-12-23 18:46 | 2882 | 84 | 88 | 0 | Derived storage obligations across instantiated layouts and connected ordinary selection to host execution, publication and retained effects. Lean accepted both modules and the distinguishing cases. |
| 2026-12-23 18:51 | 3194 | 86 | 88 | 0 | Connected contract projections to actual activations and tracked displaced owners independently of descriptor lifetime. Lean accepted the new relations and the version and range cases. |
| 2026-12-23 19:00 | 3706 | 86 | 88 | 0 | Lean checked the recursive derivation and fixed structural clauses for declarations, assignment, ordered evaluation, lexical cleanup, control and exits. Added the missing zero-result operand group and checked its distinction from value splicing. Composition is still open until its clauses are closed. |
| 2026-12-23 19:15 | 4627 | 87 | 88 | 0 | Lean checked the fixed principal clauses for structural operations, branches, calls, expressions, collections, interpolation, services and active alternatives. Each clause consumes the same typed immediate children. Retargeted host calls and contracts to one abstract project without the executable reader restriction. Nine tracker tests and file inventory passed. |
| 2026-12-23 19:34 | 5750 | 88 | 88 | 0 | Linked the static schedule, active procedures, entry order, cleanup, diagnostics and observations in Specification. Reviewed constant provenance, switch exits, comprehension contents and return publication. All 26 specification modules typechecked, including 80 small checks in SpecCases. |
