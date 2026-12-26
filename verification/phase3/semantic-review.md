# Definitions-first coverage by family

Read the [individual rules](definition-review.md) for side conditions,
negative cases and further witnesses. Each entry below identifies a
specific part of the model to reuse, then a question to check when
connecting it to the rest of the language. The boundary describes the
rule under review. Its witness can cover only part of that boundary.
A question may require a stronger definition or a derivation from an
existing one. No entry asserts that a family is complete.

Run `python3 -m verification.phase3.definition_audit --json` from the
checkout. The `semantic_review` index connects each family to its rules,
checked names, registered contexts and the other families in those
contexts. Names follow the abbreviations in the individual rule table.
The check rejects a witness cited only by an unrelated family. It cannot
check that the prose describes the Lean declaration faithfully.

### Composition at the resolved boundary

Read the questions below against the [source rules](README.md#definitions-first-extensions).
The following answers group families by the data passed between them.
They apply recursively. An enclosing form only needs another rule if it
changes the meaning or timing of a child.

* **Files, names and migration.** Use the active declarations of the
  original snapshot. Check prerequisites without using the declaration
  being enabled. Keep the lexical cursor at the declaration of an alias
  or default. Migration preserves binding identities, reflected names and
  the original file's bounds policy through specialization. Resolve a
  promoted field by its unique path and reevaluate that path at each use.
* **Native operations, arithmetic and exact numbers.** At the original
  resolved constructor, take the expected type from its enclosing position.
  Insert each required load or conversion. [Select one rule](P3GeneralMixedRule.lean)
  for its operand packs, result roles and operation. Its position in
  the resolved tree distinguishes implicit operations with the same
  span and substitutions. Inherit the pinned
  Odin operation on those operands. Apply Thor record arithmetic in field
  order and propagate each stopped component. Keep mathematical values
  separate from any storage needed to materialize, format or return them.
* **Choice, optional results and exits.** Check every retained arm against
  the same result demand. Evaluate the subject once, then only reached
  comparisons and the selected arm. Use the final status type to select
  Boolean success or a nil error. Align blanks with the destination slice
  of the pack. A failure takes the lazy default, the enclosing return
  slots or the original panic site. Evaluate explicit return operands
  before unwinding. A native return captures its values at that point.
  Run reached defers in reverse order on structured exits. Only a
  [promoting function](P3GeneralPure.lean) reloads its result slots
  after cleanup, including scalar siblings of owned results. A trap
  stops execution. A deferred body cannot return from its enclosing
  procedure, even through a branch that never runs.
* **Bindings, places, slices and iteration.** Resolve the [exact active
  slot](P3GeneralPlaceUse.lean) before checking its type and permission.
  Capture destinations before distributing results. Recheck liveness at
  access without rebinding. Preserve address effects even for skipped stores.
  An inline copy gets its own binding rights. A view keeps the original
  backing, span and epoch. Apply the selected Odin iterator's snapshot
  rule once and fetch each visit in its then-current heap. Narrow the index
  for that visit. A targeted continue advances it and a break ends it.
  For a comprehension, filter before producing a row, then preserve the
  chosen key and the current buffer through each insertion or failure.
* **Calls and specialization.** Elaborate without executing the actuals.
  [Resolve the name](P3GeneralNameRules.lean) at the call site and
  [account for every member](P3GeneralCandidates.lean) of that binding
  before ranking. An unanswered match keeps the call open. Discard a
  native mismatch or a failed constraint. Check ordinary omissions by
  binder. Use the preceding bindings for omitted dependent defaults.
  Use the [ordered clauses](P3GeneralWhere.lean) of that declaration
  with its own substitution. Stop at the first failed clause. A missing
  earlier operand cannot eliminate a competitor.
  Score each candidate under its own operand types and constraints.
  Resolve the signature before dispatch. At that exact key, a retained
  body takes precedence over any library summary. Result queries
  use the selected named signature without calling it. Reuse the full
  instance key for recursion. A callback invocation uses the captured
  target and environment even if an actual later rebinds the variable.
  Evaluate supplied expressions in written order before distributing
  packs. Retain each one's original metadata.
* **Ownership and contracts.** Project the converted arguments in the
  caller heap. Check all simultaneous reservations. Resolve a transfer
  guard from the matching invocation and result version. Replacement,
  relocation and draining update the actual owners and outstanding views.
  Check the caller continuation and the callee's exits. A named debt must
  be settled after cleanup. Check each returned owner separately.
  [Account for the caller heap](P3GeneralFunctions.lean) before
  resuming the caller. Each new live cell or ticket must be reachable
  from the actual results. An allocation followed by its release
  changes the generation counter without requiring a result.
* **Sharing and workers.** A shallow copy keeps its ticket. Strong owners
  and guards pin storage. A weak reference cannot revive an expired owner.
  Apply the [payload rules](README.md#shared-handles-and-guards) to
  that same cell on replacement, graph copy and final release.
  Use the [field group](P3GeneralWorkerFields.lean) for whole payloads and
  [ranges](P3WorkerLoans.lean) for explicit splits. Child loans end within
  their parent scope. Use the [worker protocols](../../proofs/VetWorkers.lean)
  at each actual channel, queue or synchronization operation. Submission,
  delivery, cancellation, callback completion and recovery of ownership
  are distinct events. Keep the same obligations on inline fallback.
* **Formatting and library calls.** Resolve the declaration first.
  Apply the selected provider, allocator and destination in evaluation
  order. Keep needed temporaries until their last use. Preserve partial
  writes and cleanup on failure. Invoke callbacks on the actual visited
  values. Zip borrows the original columns. Parallel mapping fixes the
  result index independently of scheduling. Use the live typed graph for
  copies and hashes, and the captured parent allocator for arena cleanup.
* **Staging, effects and errors.** Use one resolved call graph for
  effect checking and host eligibility. Carry the exact reply, reachable
  storage and accumulated effects to the continuation. Reconstruct owned
  runtime storage at the use. Suppressing advice cannot suppress a
  mandatory failure. Stop dependent work at its failed prerequisite.
* **Analysis and delivery.** The [ordinary commands](P3GeneralRequestPlan.lean)
  share this program at equal source settings. Vet ranges over its
  permitted entries. A [required call without complete evidence](P3GeneralRequestPlanCases.lean)
  leaves all three commands open. An earlier mandatory rejection still
  stands. Recheck editing conditions for each configuration.
  Cache reuse and generated files must preserve observations under
  these rules. Establishing that the implementation does so belongs to
  the later correspondence work.

**Where the argument stops.** [Source equations](P3GeneralSourceEquations.lean)
require the proposed operation to agree with an independently fixed rule
on terms of the prescribed arity. This includes retained children that
will never run. Two dictionaries satisfying these local obligations give
the same composed term. A stored name has a concrete equation using the
selected cell and the current environment. The argument is conditional
on the source equation and those inputs. For other constructors the
generic interface alone cannot tell whether a supplied equation follows
the language rule. Check which source facts select the equation and
which are legitimate inputs from Odin. A missing rule remains open.

## Language

| Family | Witness | Rule boundary | Composition question |
| --- | --- | --- | --- |
| requests | Source.Sequence.agrees Source.selected Names.visible Source.Sequence.Fold.Catalog.available Source.Sequence.Fold.Catalog.bound Source.Sequence.Fold.Catalog.Tests.activeOnly Source.Sequence.Fold.Catalog.Tests.liveGlobal Source.Sequence.Fold.Catalog.Tests.collision Source.Sequence.Fold.Catalog.Tests.localOnly Source.Sequence.Fold.Catalog.Tests.selectionBeforeSibling Source.Sequence.Fold.Catalog.Tests.comma Source.NameRules.unique Source.NameRules.alias Source.NameRules.current Source.NameRules.connects Source.NameRules.prescribed Source.NameRules.commands Source.NameRules.Tests.initializer Source.NameRules.Tests.sibling Source.NameRules.Tests.noRetry Source.NameRules.Tests.initializerScope Source.NameRules.Tests.activation Source.NameRules.Tests.reads Source.NameRules.Tests.noUpgrade Source.NameRules.Tests.noSubstitute Requests.normalize Requests.common Requests.shared Requests.selected Requests.transport Requests.ordinary Requests.Tests.parse Requests.Tests.agree Requests.Tests.retained Requests.Tests.different Requests.Tests.separate Requests.Tests.snapshots | Selection uses the invocation and file conditions. Lookup uses declaration identity, visibility and lexical priority. | Do all imported and conditional files contribute exactly their active declarations to the same environment before resolving uses? |
| migration | Rename.reflected Dialect.policy Source.FileRules.selected Source.FileRules.anchored Source.FileRules.origin Source.FileRules.consistent Source.FileRules.preserves Source.FileRules.Tests.sources Source.FileRules.Tests.changed Source.FileRules.Tests.absent | Renaming carries declaration identity. Bounds policy belongs to the originating file. | Do nested generic bodies and reflection refer to the defining occurrence even when instantiated from a file with a different policy? |
| native | Resolved.Core.InlineScalar.agreement Source.Wiring.ready Source.Wiring.original Source.Wiring.matched Source.Wiring.behavior Source.Wiring.prepared Source.Wiring.Tests.connects Source.Wiring.Tests.sameOutcome Source.Wiring.Tests.reordered Source.Wiring.Tests.wrongPlace Source.Wiring.covered Source.Wiring.stable Source.Wiring.Tests.shared Source.Wiring.Tests.changed Source.Mixed.unchanged Source.Mixed.aligned Source.Mixed.each Source.Mixed.exactPacks Source.Mixed.unique Source.Mixed.commands Source.Mixed.Tests.dialects Source.Mixed.Tests.noShortcut Source.Mixed.Tests.retained Source.Mixed.Tests.skipped Source.Mixed.Tests.wrongPermission Source.Equations.prescribed Source.Equations.replace Source.Equations.call Source.Equations.start Source.Equations.Tests.formedExample Source.Equations.Tests.unselected Source.Equations.Tests.noEager Source.Equations.stored Source.Equations.Tests.location Source.Equations.Tests.wrongPartition Source.Mixed.uniquePosition Source.Equations.Tests.sharedSpan Source.Equations.Tests.distinctPositions Source.PlaceUse.captured Source.PlaceUse.Tests.capturedName | Unchanged Odin operations inherit native results and allowed evaluation orders with the effective file policy. | How are mixed expressions partitioned so that each native segment receives the right expected types, places and effect order? |
| arithmetic | Source.Sequence.Static.pending Application.Conditions.exactType Collection.fixed Collection.shallow | Sequence and record operations use converted element types and shallow copies. Scalar operators retain their selected domains. | Do nested aggregates pass their context inward and preserve shared backing and allocation errors through fieldwise operations? |
| expressions | Resolved.Core.Big.unpack | Exact numbers have a mathematical value and a storage representation with independent validity conditions. | Which conversions cross the native boundary and who owns each temporary or embedded result on every exit? |
| selection | Choice.endpoints Choice.requiredDefault | Cases require typed coverage. Runtime selection respects case priority and the chosen result pack. | Are coverage, conversions and skipped destinations derived from the same scrutinee type even for unevaluated cases? |
| choice | Control.unwind Control.lifo | The control machine propagates results and effects and unwinds reached registrations in reverse order. | Does every transferred exit target the correct enclosing scope and carry the correct result slots through deferred actions? |
| promotion | Names.explicit Names.Using.collisionFree Names.Using.compose Names.Using.current Names.Using.Tests.nested Names.Using.Tests.shadow Names.Using.Tests.stopped Names.Using.Tests.sameSlot | Explicit selection and promoted fields have different lookup paths. | Which declaration supplies a promoted field through nested embeddings or pointer indirection and where is ambiguity rejected? |
| iteration | Iteration.overflow | Index conversion checks representability at each visit. | Which iterator snapshots a descriptor, which accesses live backing and how do labeled exits and mutation affect later visits? |
| optional | Optional.failPanic Optional.Tests.transfer | The status selects a payload, lazy fallback, early return or panic. | How are status polarity, result positions, discards, cleanup and original panic location obtained for arbitrary result packs? |
| containers | Gather.Captured.construct Gather.snapshotEntries Gather.allocation | Visits copy typed contributions. Sequences retain order and keyed outputs use native equality. Failed storage operations dispose of outstanding construction buffers. | Does the iterator supply live operands, key comparison and precisely the buffers held at each failure, including after relocation? |
| slices | History.SourcePlace.Inline.Backing.capturedAt History.SourcePlace.Inline.Backing.throughAlias History.SourcePlace.Inline.Backing.grew History.SourcePlace.Inline.Backing.Tests.relocationRights History.SourcePlace.Inline.permitsAddress History.SourcePlace.Inline.inside History.SourcePlace.Inline.noRefresh History.SourcePlace.Calls.Rows.afterGrowth History.SourcePlace.Calls.erasure History.SourcePlace.Calls.crosses History.SourcePlace.localHeader History.Origins.Storage.Growth.fromFiles Cell.path Gather.stale Source.PlaceUse.selected Source.PlaceUse.absent Source.PlaceUse.readAt Source.PlaceUse.pointed Source.PlaceUse.Tests.activation | The sequence policy selects the index. A view retains its origin, range and generation. | Does every projected view inherit the right layout, authority and owner epoch across calls and resizing? |
| places | Control.assigned Choice.noStore Source.PlaceUse.uses Source.PlaceUse.writeAt Source.PlaceUse.Tests.rights Source.PlaceUse.Tests.forbidden | Captured destinations and evaluated results are distinct. A skipped store retains earlier effects. | Are overlapping fields and headers resolved at the correct time when later arguments mutate an earlier base? |
| bindings | Control.imageLocked Gather.copyLaw | Copying an inline value clears inline restrictions while references retain backing restrictions. | Which fields and results acquire authority when a nested pattern, implicit return or callback copies a value? |
| specialization | Source.Sequence.Static.authorized Source.Sequence.Fold.Inference.agreement Source.Sequence.Fold.Inference.identity Source.Sequence.Fold.Inference.repeatWithin Source.Sequence.Fold.Ranking.tie Source.Sequence.Fold.bestScore Source.Sequence.Fold.Inference.Tests.reordered Source.Sequence.Fold.Inference.Tests.distinctResult Source.Sequence.Fold.Inference.Tests.scores Application.Conditions.justified Application.Callable.fromGroup Functions.transitive Source.Sequence.Fold.Variadic.arity Source.Sequence.Fold.Variadic.ordinary Source.Sequence.Fold.Variadic.Tests.crosses Source.Sequence.Fold.Variadic.Tests.shape Source.Sequence.Fold.Variadic.Tests.descriptors Source.Sequence.Fold.Variadic.Tests.roles Source.Sequence.Fold.Variadic.Tests.wrongGrade Source.Sequence.Fold.Variadic.Tests.routed Source.Sequence.Fold.Variadic.Tests.omitted Source.Sequence.Fold.Ranking.preservesIdentity Source.Sequence.Fold.Ranking.known Source.Sequence.Fold.Variadic.Tests.twoCandidates Source.Sequence.Fold.Variadic.Tests.wholeOrPart Source.Sequence.Fold.Variadic.Tests.badConversion Source.Sequence.Fold.Variadic.Tests.mixed Source.Sequence.Fold.Choices.membership Source.Sequence.Fold.Choices.reviewed Source.Sequence.Fold.Choices.original Source.Sequence.Fold.Choices.missing Source.Sequence.Fold.Choices.Tests.coverage Source.Sequence.Fold.Choices.Tests.notChosen Source.Sequence.Fold.Choices.Tests.allFailed Source.Sequence.Fold.Choices.Tests.tied Source.Sequence.Fold.Choices.Tests.fixedCall Source.Sequence.Fold.Choices.Tests.declaration Source.Sequence.Fold.Choices.Tests.alias Source.Sequence.Fold.Choices.Tests.storage | A reachable instance uses the selected declaration and the actual type and value bindings. | How are candidate elimination, constraint checking and recursive reuse derived together for dependent and higher-order calls? |
| callback | Application.Callable.initial ParameterUse.pass ParameterUse.Tests.fixedReader ParameterUse.Tests.mutableCell ParameterUse.Tests.viaHelper ParameterUse.Tests.mutating ParameterUse.Tests.unseen ParameterUse.unknown ParameterUse.explicitWrite Application.Callable.exactly Application.Callable.pureTarget Resolved.Core.Targets.recovered | A callback value selects a target under its signature and lifetime constraints. | Do stored, passed and returned callbacks retain their selected instance, captures and permitted effects across reassignment? |
| inline-default | Application.Callable.fallback Application.omission Application.override | Omission and supplying an explicit value are different call forms. | Are multiple defaults elaborated under the right declaration environment and parameters, including explicit nil and dependent callbacks? |
| result-query | Application.Callable.stableQuery Application.probeIff Application.noValue | A result query uses the call signature without executing the call. | Do queries on computed targets and overloads preserve all result names and types that actual instantiation would select? |
| dependent-type | Application.Callable.dependent Source.Sequence.Fold.inferredQuery Source.Sequence.Fold.specialized Source.Sequence.Fold.TypeTests.filled Source.Sequence.Fold.TypeTests.wrongOrder Application.fromCall Application.noForward | Default type expressions can depend on prior bindings. | Does each supplied or inferred type constrain later defaults, field expansion and result queries consistently? |
| application | Source.Sequence.Fold.enteredCallback Source.Sequence.Fold.afterWrites Source.Sequence.Fold.rebinding Source.Sequence.Fold.captureAfterErasure Source.Sequence.Fold.beforeErasure Source.Sequence.Fold.applied Application.writtenOrder | Argument expressions run in written order before mapping results to slots and metadata. | Which source occurrence and evaluation supplies each forwarded, variadic or named actual and its caller information? |
| ownership | History.SourcePlace.Calls.Replay.settled History.SourcePlace.Calls.Replay.historyOf Pure.Settlement.functionExit History.Origins.Storage.Growth.selectedProgram History.Origins.oneHistory Staging.Publication.Serial.materialize Staging.Publication.Serial.checked Staging.Publication.fromDelivery Resolved.Core.Delivery.allProducers .Calls.Owners.emptyBinding | A named ownership obligation requires release or transfer on the relevant paths. The result must retain a valid owner. | Does every exit classify repeated, nested and temporary allocations and distinguish their aliases from independently owned results? |
| contracts | History.SourcePlace.Calls.Mixed.Packs.selected History.SourcePlace.Calls.Mixed.Packs.Tests.incompatible History.SourcePlace.Calls.Mixed.Packs.together History.SourcePlace.Calls.Products.sourceInitial History.SourcePlace.Calls.Products.resultFromSource History.SourcePlace.Calls.Products.Tests.bareSlots History.SourcePlace.Calls.Products.updated History.SourcePlace.Calls.Products.crossing History.SourcePlace.Calls.Products.Tests.readEffect History.SourcePlace.Calls.Products.exactPlace History.SourcePlace.Calls.Products.claimed History.SourcePlace.Calls.Products.sourceContract History.SourcePlace.Calls.Products.Tests.mixedTransfer History.SourcePlace.Calls.Mixed.parentAtSource History.SourcePlace.Calls.Mixed.flagFromSource History.SourcePlace.Calls.Mixed.retainsParents History.SourcePlace.Calls.Mixed.resumesWithGuard History.SourcePlace.Calls.Mixed.guardedCall History.SourcePlace.Calls.Mixed.guardedDestination History.SourcePlace.Calls.Mixed.argumentFromSource History.SourcePlace.Calls.Mixed.projectedFrom History.SourcePlace.Calls.Mixed.ownerInHistory History.SourcePlace.Calls.Mixed.offered History.SourcePlace.Calls.Mixed.Tests.certifiedCleanup History.SourcePlace.Calls.Mixed.combined History.SourcePlace.Calls.Replay.Accounting.allCalls History.SourcePlace.Calls.Replay.Accounting.linearObligation History.SourcePlace.Calls.Replay.Accounting.exactlyOne History.SourcePlace.Calls.Replay.Accounting.publication History.SourcePlace.Calls.Replay.Accounting.selectedGuard History.SourcePlace.Calls.Replay.Loans.completeVisits History.SourcePlace.Calls.Replay.Loans.untouchedIff History.SourcePlace.Calls.Replay.Loans.permitted History.SourcePlace.Calls.Replay.Loans.returned History.SourcePlace.Calls.Replay.Loans.durationIff History.SourcePlace.Calls.Mixed.fromSource History.SourcePlace.Calls.Mixed.settled History.SourcePlace.Calls.Mixed.everyPlan History.SourcePlace.Calls.Replay.lockedOperand History.SourcePlace.Calls.Replay.callOrder History.SourcePlace.Calls.Replay.indexed History.SourcePlace.Calls.Replay.elaborated History.SourcePlace.Calls.Replay.Tests.borrowed History.SourcePlace.Calls.Replay.identifiedView History.SourcePlace.Calls.Replay.transferred History.SourcePlace.Calls.Replay.firstExit History.Origins.certified Resolved.Core.Transfer.Lists.Descriptor.fromCall Agreement.Activation.Stack.entered Agreement.Activation.Stack.returned Agreement.Activation.requirements Agreement.Activation.issued Agreement.chain Agreement.obligation Agreement.onEveryExit Agreement.separated | Conditions govern access, transfer and frame obligations at the callee and caller. | How are actual component paths, guards and alias conflicts derived for indirect calls and nontrivial forwarding? |
| container-contracts | History.SourcePlace.Calls.Mixed.Tests.paymentEvidence History.SourcePlace.Calls.Mixed.noRefresh History.SourcePlace.Calls.Rows.afterStore History.Origins.Storage.Source.delivered History.Origins.Storage.atTransfer Resolved.Core.Transfer.Lists.Descriptor.Tests.exitsAgree Resolved.Core.Transfer.Lists.Descriptor.returned Agreement.distinctPlaces Agreement.Executed.responsibility Resolved.Core.Transfer.Lists.checkedTransfer Resolved.Core.Transfer.Lists.Tests.success Resolved.Core.Transfer.Binding.both Resolved.Core.Nested.checkedDrain | A successful delivery transfers a live ticket into a distinct destination. Drain checks use the remaining owner set. | How do several demands on the same call interact and how do reservation, relocation, replacement and partial failure affect existing owners? |
| shared-tickets | .Tickets.guardRights | Access depends on a live ticket with the required rights. | How do nested values, release and failed acquisition change the tickets visible to each caller? |
| concurrent-contracts | .Workers.separate .Workers.mustWait Source.WorkerFields.before Source.WorkerFields.exact Source.WorkerFields.distinct Source.WorkerFields.reserve Source.WorkerFields.noLaunch Source.WorkerFields.inline Source.WorkerFields.groupSafe Source.WorkerFields.together Source.WorkerFields.Tests.allFields Source.WorkerFields.Tests.shared Source.WorkerFields.Tests.conflict Source.WorkerFields.Tests.dropped Source.WorkerFields.Tests.cannotRefresh Source.WorkerFields.Tests.noWrites Source.WorkerFields.Tests.once Source.WorkerFields.Tests.noBacking Source.WorkerFields.Tests.reuse | Worker access requires separation and the specified completion order. | Which aliases and effects cross a launch, a failed launch, a channel operation or a nested join? |
| format | Formatting.convertAll .Interpolation.emptyLiteral | Interpolation observes fields in order with their format options and temporary lifetime. | Which provider and conversion handle each actual type and when can an earlier temporary be released if later fields share storage? |
| format-library | Formatting.borrowed Formatting.ordered Formatting.Delivery.refused Formatting.Delivery.extent Formatting.Delivery.separate Formatting.Delivery.delivered Formatting.Delivery.fresh Formatting.Delivery.Tests.partialWrite Formatting.Delivery.Tests.invalidCounts Formatting.Delivery.Tests.callback Formatting.Delivery.Tests.allocator Formatting.Delivery.Tests.wrongSize | Formatting helpers distinguish borrowed results from allocated output and ordered argument effects. | Do caller buffers, custom allocators and providers preserve the right lifetime and partial writes on each exit? |
| library-openings | Names.requested Services.Library.direct Services.Library.intrinsic Services.Library.ordinary Services.Library.Tests.precedence Services.Library.Tests.foreignKey | Explicit, selected and wildcard imports introduce different name sets. | Does the active export table and local shadowing select the requested basic operation in each file? |
| slice-services | Services.eager Services.Tests.calls Services.Library.direct Services.Library.intrinsic Services.Library.ordinary Services.Library.reverse Services.Library.Tests.precedence Services.Library.Tests.foreignKey Services.Library.Tests.direction | Eager reductions capture arguments while callback services observe the appropriate elements at each step. | Do the actual comparator, storage and allocation policy determine mutations and failed operations in the same heap as the caller? |
| zip | Services.column Services.Zip.captures Services.Zip.Tests.names Services.Zip.Tests.exact Services.Zip.Tests.noSwap Services.Zip.Tests.empty | A zipped view follows the shortest column and preserves shallow backing. | Do named and promoted rows, returned views and changing headers use the original column identities and epochs? |
| scoped-arenas | Services.drains .Arena.exactCleanup | Arena lifetime governs managed storage and restoration of the saved parent. | Which allocations belong to the arena across nested scopes, deferred calls, reset and failure? |
| graph-copy | .Graph.deepclone .Graph.deepfree | Deep operations use a graph of supported values and references. | Which logical roots, shared interiors, overlapping views and cycles are represented by the concrete value layout? |
| parallel-map | Services.job Services.named | Jobs and named result storage must agree on shape and individual positions. | How do arbitrary callback effects, worker creation failure, fallback and synchronization determine all allowed observations? |
| library | Services.chunked | Logical value hashing consumes typed content under the chosen algorithm. | Which bytes, borrows and cycle restrictions follow from each input layout and equality policy? |
| staging | Source.Sequence.Fold.sameEffects Source.Sequence.Fold.dispatched Source.Sequence.Fold.prefixes Source.Sequence.Fold.nestedTarget Source.Sequence.Fold.Retained.outcome Source.Sequence.Fold.Retained.admitted Source.Sequence.Fold.publicPrefixes Source.Sequence.Fold.samePrimitive Source.Sequence.Fold.withinHost Source.Sequence.Fold.Placement.compose Source.Sequence.Fold.Placement.staysOff Source.Sequence.Fold.Placement.skipped Source.Sequence.Fold.Placement.previous Source.Sequence.Fold.Placement.sameAction Source.Sequence.Fold.Placement.placed Source.Sequence.Fold.Placement.Tests.child Source.Sequence.Fold.Placement.Tests.placement Source.Sequence.Fold.Placement.Tests.possible Source.Sequence.Fold.Placement.Tests.query Source.Sequence.Fold.Placement.Tests.guarded Source.Sequence.Fold.Placement.Tests.targets Source.Sequence.Fold.Placement.Tests.nativeFlags Source.Sequence.Fold.Placement.Tests.marked Source.Sequence.Fold.Origin.owner Source.Sequence.Fold.Origin.single Source.Sequence.Fold.Origin.Tests.keepsOrigin Source.Sequence.Fold.Origin.Tests.shadow Source.Sequence.Fold.Origin.Tests.changedRoot Source.Sequence.Fold.Origin.Tests.cycle Source.Sequence.Fold.Origin.Tests.wrongInstance Source.Sequence.Fold.entireDomain Source.Sequence.Fold.callbackKey Source.Sequence.Fold.Incoming.readRequiresLive Source.Sequence.Fold.Incoming.before Source.Sequence.Fold.Incoming.Tests.anyCallback Source.Sequence.Fold.Incoming.Tests.cannotSkip Source.Sequence.Fold.Incoming.Tests.conditionalTake Source.Sequence.Fold.Incoming.Tests.noExtraSeparation Source.Sequence.Fold.Incoming.Tests.explicitMutable Source.Sequence.Fold.Incoming.included Source.Sequence.Fold.Incoming.exposed Source.Sequence.Fold.Incoming.inhabits Source.Sequence.Fold.Incoming.Tests.nestedCallback Source.Sequence.Fold.Incoming.Tests.rowHeader Source.Sequence.Fold.Incoming.Tests.noOmittedHeader Source.Sequence.Fold.Incoming.Tests.arrayLimit Source.Sequence.Fold.Incoming.Tests.inactiveUnion Source.Sequence.Fold.Incoming.Tests.cannotHideTarget Source.Sequence.Fold.Incoming.window Source.Sequence.Fold.Incoming.projectedAuthority Source.Sequence.Fold.Incoming.Tests.nestedField Source.Sequence.Fold.Incoming.Tests.distinctPaths Source.Sequence.Fold.Incoming.Tests.writerRejected Source.Sequence.Fold.Incoming.Tests.badClauses Source.Sequence.Fold.inProgram Source.Sequence.Fold.checkedTarget Source.Sequence.Fold.callbackBarrier Source.Sequence.Fold.crossing Source.Sequence.Fold.everyDependency Source.Sequence.Fold.everyPrefix Source.Sequence.Fold.demanded Source.Sequence.Fold.continues Source.Sequence.Fold.sourceContinuation Source.Sequence.Fold.snapshotCells Source.Sequence.Fold.snapshotPaths Source.Sequence.Fold.snapshotResult Source.Sequence.Fold.ContinuationTests.stillNested Source.Sequence.Fold.ContinuationTests.stillOwned Source.Sequence.Fold.ContinuationTests.noUnrelatedCell Source.Sequence.Fold.ContinuationTests.noRelease Staging.Publication.Serial.allocate Staging.Publication.Serial.edges Source.Sequence.Static.permitted Source.Sequence.mandatory Source.Sequence.divergent Staging.Publication.backward Application.Callable.cannotStage Staging.transitive Staging.single Source.Sequence.Fold.depthLimit Source.Sequence.Fold.LayoutTests.scalarFamilies Source.Sequence.Fold.LayoutTests.distance Source.Sequence.Fold.LayoutTests.limit Source.Sequence.Fold.LayoutTests.recursive Source.Sequence.Fold.LayoutTests.missing Source.Sequence.Fold.LayoutTests.inline Source.Sequence.Fold.Incoming.Ports.guarded Source.Sequence.Fold.Incoming.Ports.Tests.fields Source.Sequence.Fold.Incoming.Ports.Tests.signature Source.Sequence.Fold.Incoming.Ports.Tests.omitted Source.Sequence.Fold.Incoming.Ports.Tests.noHiddenSlice Source.Sequence.Fold.Incoming.Ports.Tests.extraFlag Source.Sequence.Fold.Incoming.Ports.Tests.fakeGuard Source.Sequence.Fold.Incoming.Ports.Tests.resultNames Source.Sequence.Fold.Incoming.Ports.Tests.differentKinds Source.Sequence.Fold.Incoming.Ports.Tests.linked Source.Sequence.Fold.requiredClauses Source.Sequence.Fold.noSubstitute Source.Sequence.Fold.sameSource Source.Sequence.Fold.Incoming.Ports.Tests.forms Source.Sequence.Fold.Incoming.Ports.Tests.mandatory Source.Sequence.Fold.Incoming.Ports.Tests.grouped Source.Sequence.Fold.Incoming.Ports.Tests.misplaced Source.Sequence.Fold.Incoming.Ports.Tests.noLostSibling | A required compile-time computation uses the selected mode and a valid staged result. | Do target-dependent types, transitive effects, owned results and reconstructed aliases agree across the host and runtime heaps? |
| compile-choice | Source.inactive Source.Sequence.Fold.Guards.ordinary Source.Sequence.Fold.Guards.once Source.Sequence.Fold.Guards.stop Source.Sequence.Fold.Guards.exposure Source.Sequence.Fold.Guards.hidden Source.Sequence.Fold.Guards.first Source.Sequence.Fold.Guards.later Source.Sequence.Fold.Guards.staticChoice Source.Sequence.Fold.Guards.Tests.comma Source.Sequence.Fold.Guards.Tests.range Source.Sequence.Fold.Guards.Tests.unreached Source.Sequence.Fold.Guards.Tests.miss Source.Sequence.Fold.Guards.Tests.beforeLabels Source.Sequence.Fold.Prerequisites.earlier Source.Sequence.Fold.Prerequisites.sameBinding Source.Sequence.Fold.Prerequisites.needed Source.Sequence.Fold.Prerequisites.agree Source.Sequence.Fold.Prerequisites.group Source.Sequence.Fold.Prerequisites.fixed Source.Sequence.Fold.Prerequisites.precedes Source.Sequence.Fold.Prerequisites.resumes Source.Sequence.Fold.Prerequisites.earlierPath Source.Sequence.Fold.Prerequisites.decreases Source.Sequence.Fold.Prerequisites.noCycle Source.Sequence.Fold.Prerequisites.joined Source.Sequence.Fold.Prerequisites.Tests.forward Source.Sequence.Fold.Prerequisites.Tests.recursion Source.Sequence.Fold.Prerequisites.Tests.skipped Source.Sequence.Fold.Prerequisites.Tests.changedBinding Source.Sequence.Fold.Prerequisites.Tests.ready Source.Sequence.Fold.Prerequisites.Tests.linked Source.Sequence.Fold.Prerequisites.Tests.selfSupport Source.Sequence.Fold.Prerequisites.Tests.mutualValues Source.Sequence.Fold.Prerequisites.Tests.conditionalCycle Source.Sequence.Fold.LocalWhen.prefixOnly Source.Sequence.Fold.LocalWhen.selected Source.Sequence.Fold.LocalWhen.Tests.twoPoints Source.Sequence.Fold.LocalWhen.Tests.ordinary Source.Sequence.Fold.LocalWhen.Tests.missing Source.Sequence.Fold.LocalWhen.Tests.prior | Compile-time selection controls which declarations and operations participate. | When a selector itself requires execution, how are its inputs resolved before checking the selected arm across files? |
| failures | Policy.nested Source.rejectEarly Source.Checks.checked Source.Checks.firstUse Source.Checks.regroup Source.Checks.clean Source.Checks.sequential Source.Checks.refused Source.Checks.completed Source.Checks.sourceError Source.Checks.vetted Source.Checks.projected Source.Checks.accounted Source.Checks.Tests.independent Source.Checks.Tests.beforeJobs Source.Checks.Tests.pending Source.Checks.Tests.active Source.Checks.Tests.nestedNotes Source.Checks.Tests.invalidNote | A mandatory failure retains its original cause and location. | How do independent failures, nested expansions, advice and dependent diagnostics combine under each command? |
| effects | Policy.enforced Resolved.Core.Allocation.chargeExists | Declaration policies constrain effects or reporting within their respective scopes. | Do generated operations and indirect calls contribute all relevant effects while suppressed advice leaves mandatory errors visible? |

## Command policy

| Family | Witness | Rule boundary | Composition question |
| --- | --- | --- | --- |
| analysis | Agreement.Activation.Stack.following Source.Sequence.verdict Accesses.vetted Accesses.trace Requests.Plan.entries Requests.Plan.installed Requests.Plan.decision Requests.Plan.reached Requests.Plan.Tests.prepared Requests.Plan.Tests.throughJob Requests.Plan.Tests.sameProgram Requests.Plan.Tests.original Requests.Plan.Tests.absent Requests.Plan.Tests.profile | Safety needs coverage of all admitted executions. A bad trace, missing evidence and cleanup questions have distinct meanings. | Does each configuration supply the same operations, source occurrences and effects to the verdict and edit policies as ordinary execution? |

## Later implementation correspondence

| Family | Witness | Rule boundary | Composition question |
| --- | --- | --- | --- |
| delivery | Dialect.policy Rename.keeps | Observable behavior, errors, type identity and policy must survive delivery. | Does the shipped pipeline preserve those observations through all generated files, resource paths and instrumentation? |
| cache | reuse | Reuse must preserve the observation of an isolated computation. | Does each actual hit use matching inputs and reproduce all required effects, diagnostics and results? |
