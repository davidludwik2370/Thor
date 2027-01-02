# Stage 1 · Where to start on each open item

[Audit and estimates](memory-audit.md) · [Original scope of each item](../../docs/validation/translation-coverage.md) · [Exact dependencies](../../docs/validation/translation-correspondence.json)

The count is the number of existing scoped obligations with proofs for the
rule. The example links to **one** of their lemmas. A dash means this rule
has no credited lemma in the inventory. The two codes describe the first
useful work on the broader open obligations. Extent concerns the full
range of a rule. Interaction concerns its use with other rules.

* **L** · Lift a local argument over more cases or continuations. Its
  existing representation already expresses the relevant property.
* **P** · Prove a missing premise or correspondence between existing
  representations, for example that every actual edge is included.
* **D** · Define an additional relation or transition before that proof,
  for example relating all reachable paths to a set of aliases.
* **X** · Separate from this safety plan. The other codes identify a
  safety contribution even when non-memory obligations also remain.

The number after a letter is the proposed first stage for that work.
Stage 7 checks observable behavior only. A code does not imply that one
stage settles the whole item. The classifications are engineering judgments.
Every extent, interaction and representation entry remains open.

| Rule | Scoped | Reusable example | Extent | Interaction | Next issue |
| --- | ---: | --- | --- | --- | --- |
| [program-selection](../../docs/language-rules.md#program-selection) | 5 | [ThorPackage.inactive_suffix](../../proofs/ThorPackage.lean#L145) | X | P6 | Derive selected startup roots and inactive files from the complete request. |
| [program-odin](../../docs/language-rules.md#program-odin) | 10 | [ThorAccounting.partition](../../proofs/ThorAccounting.lean#L41) | X | X | Preserve native bindings and SDK identity across rewrites and file policies. |
| [program-migration](../../docs/language-rules.md#program-migration) | 0 | — | X | P5 | Carry per-file bounds defaults through mixed policies. Reflection is separate. |
| [names-scope](../../docs/language-rules.md#names-scope) | 35 | [ThorResolve.fresh](../../proofs/ThorResolve.lean#L58) | X | P4 | Keep identities distinct across repeated instantiations and generated captures. |
| [names-import](../../docs/language-rules.md#names-import) | 9 | [ThorPackage.origin](../../proofs/ThorPackage.lean#L613) | X | X | Carry selected private and overloaded members through SDK adaptation. |
| [names-using](../../docs/language-rules.md#names-using) | 3 | [ThorIdentity.unique_field](../../proofs/ThorIdentity.lean#L430) | X | P2 | Establish storage paths for promoted fields through embeddings. |
| [names-location](../../docs/language-rules.md#names-location) | 4 | [ThorPackage.positioned](../../proofs/ThorPackage.lean#L618) | X | P7 | Relate original and generated spans after nested helper insertion. |
| [eval-order](../../docs/language-rules.md#eval-order) | 14 | [ThorEvaluation.invoke_sim](../../proofs/ThorEvaluation.lean#L29) | P5 | P3 | Recover each attempted operation, including the lifetime of generated places. |
| [eval-choice](../../docs/language-rules.md#eval-choice) | 5 | [ThorLower.short_circuit](../../proofs/ThorLower.lean#L72) | L5 | P3 | Relate evaluated arms to dynamic registrations, including elided assertions. |
| [eval-exit](../../docs/language-rules.md#eval-exit) | 12 | [ThorFlow.initialized](../../proofs/ThorFlow.lean#L43) | P3 | P3 | Relate result slots, pending actions and forwarded owners across jumps. |
| [eval-defer](../../docs/language-rules.md#eval-defer) | 7 | [VetFlow.defer_order](../../proofs/VetFlow.lean#L111) | L3 | P3 | Derive the registration stack on each edge before applying LIFO unwinding. |
| [eval-trap](../../docs/language-rules.md#eval-trap) | 4 | [ThorSemantics.abort](../../proofs/ThorSemantics.lean#L69) | P5 | L5 | Recover checked and elided sites and prove prefix safety at a stopping edge. |
| [storage-generation](../../docs/language-rules.md#storage-generation) | 6 | [VetGenerations.move_expires_aliases](../../proofs/VetGenerations.lean#L54) | P2 | D2 | Tie old and new epochs to events and enumerate reachable alias paths. |
| [storage-access](../../docs/language-rules.md#storage-access) | 6 | [ThorRegions.header_exact](../../proofs/ThorRegions.lean#L61) | D2 | P2 | Add byte layout and alignment evidence and thread permission through reborrows. |
| [storage-clean](../../docs/language-rules.md#storage-clean) | 7 | [ThorSafety.transfer](../../proofs/ThorSafety.lean#L298) | P3 | L3 | Derive actual handoffs and preserve debts through every continuation. |
| [binding-immutable](../../docs/language-rules.md#binding-immutable) | 3 | [ThorPackage.protected_slot](../../proofs/ThorPackage.lean#L571) | P2 | P2 | Relate initialization to lifetime. Separate write authority on a cell from authority on its pointee. |
| [binding-slice](../../docs/language-rules.md#binding-slice) | 5 | [ThorAccess.write_allowed](../../proofs/ThorDispatch.lean#L535) | P4 | L2 | Preserve origin and read permission through calls and nested projections. |
| [expr-array](../../docs/language-rules.md#expr-array) | 4 | [ThorLibrary.array_order](../../proofs/ThorLibrary.lean#L319) | X | P3 | Prove ownership of the initialized prefix under element effects. |
| [expr-membership](../../docs/language-rules.md#expr-membership) | 3 | [ThorExpr.membership](../../proofs/ThorExpr.lean#L63) | X | P4 | Account for comparator effects after materializing the container. |
| [expr-interval](../../docs/language-rules.md#expr-interval) | 4 | [ThorTranslation.endpoints](../../proofs/ThorTranslation.lean#L87) | X | X | Cover typed endpoints and overloaded comparison semantics. |
| [expr-constraint](../../docs/language-rules.md#expr-constraint) | 1 | [ThorCalls.filtering](../../proofs/ThorCalls.lean#L34) | X | P4 | Resolve dependencies and separate witnesses from executed calls. |
| [expr-ternary](../../docs/language-rules.md#expr-ternary) | 3 | [ThorFlow.arm_result](../../proofs/ThorFlow.lean#L1469) | X | L3 | Thread the chosen continuation through scope exit. |
| [expr-repeat](../../docs/language-rules.md#expr-repeat) | 4 | [ThorText.copies_size](../../proofs/ThorLibrary.lean#L688) | D2 | P3 | Check byte-size overflow. Keep live temporaries until the last operand use and discharge them. |
| [expr-concat](../../docs/language-rules.md#expr-concat) | 2 | [ThorValues.extent](../../proofs/ThorValues.lean#L108) | X | P2 | Preserve captured views when spreading and reallocating. |
| [expr-power](../../docs/language-rules.md#expr-power) | 5 | [ThorExpr.power](../../proofs/ThorExpr.lean#L40) | X | P2 | Prove that the original destination is still valid after operand effects. |
| [expr-struct](../../docs/language-rules.md#expr-struct) | 6 | [ThorCore.update_field](../../proofs/ThorCore.lean#L128) | D2 | P2 | Relate offsets and overlapping fields to typed stores. |
| [loop-typed](../../docs/language-rules.md#loop-typed) | 4 | [ThorCompose.range_preserved](../../proofs/ThorCompose.lean#L284) | X | P3 | Preserve captured bindings and per-iteration cleanup at post and continue. |
| [index-sequence](../../docs/language-rules.md#index-sequence) | 39 | [ThorSemantics.element_range](../../proofs/ThorSemantics.lean#L227) | P2 | P5 | Carry actual evaluated places through intervening writes and bounds policy. |
| [index-view](../../docs/language-rules.md#index-view) | 12 | [ThorSemantics.subview](../../proofs/ThorSemantics.lean#L239) | L2 | P2 | Preserve base, length, capacity and permission across nested views and resize. |
| [format-fields](../../docs/language-rules.md#format-fields) | 3 | [ThorLibrary.format_order](../../proofs/ThorLibrary.lean#L519) | X | X | Specify the complete byte grammar and ordered failures. |
| [format-life](../../docs/language-rules.md#format-life) | 5 | [ThorLifetime.temporary](../../proofs/ThorLifetime.lean#L304) | P3 | L3 | Derive temporary versus named storage and transfer on each return. |
| [format-helpers](../../docs/language-rules.md#format-helpers) | 1 | [ThorServices.agrees](../../proofs/ThorServices.lean#L93) | X | P4 | Check the actual helper effect and allocation summary at nested calls. |
| [collection-build](../../docs/language-rules.md#collection-build) | 7 | [ThorHelpers.transfer_builder](../../proofs/ThorHelpers.lean#L86) | P2 | P3 | Track initialized elements through growth, partial construction and exit. |
| [collection-set](../../docs/language-rules.md#collection-set) | 2 | [ThorSets.set_operation](../../proofs/ThorSets.lean#L45) | P2 | P3 | Link table and key-copy identities to actual updates and retained owners. |
| [switch-result](../../docs/language-rules.md#switch-result) | 3 | [ThorTree.nesting](../../proofs/ThorTree.lean#L188) | X | P3 | Carry each output path to the correct slot before cleanup. |
| [switch-skip](../../docs/language-rules.md#switch-skip) | 3 | [ThorControl.skip](../../proofs/ThorControl.lean#L79) | P2 | P3 | Preserve old owners on unselected destinations, including overlap. |
| [switch-compare](../../docs/language-rules.md#switch-compare) | 5 | [ThorFlow.pattern_hit](../../proofs/ThorFlow.lean#L1303) | X | L3 | Relate the selected edge to its break destination and unwind. |
| [optional-panic](../../docs/language-rules.md#optional-panic) | 4 | [ThorLibrary.status_once](../../proofs/ThorLibrary.lean#L958) | X | L5 | Interpret stopping prefixes without imposing normal return duties. |
| [optional-list](../../docs/language-rules.md#optional-list) | 4 | [ThorControl.lazy_defaults](../../proofs/ThorControl.lean#L102) | X | L3 | Account for surviving fallback values and effects only on selected arms. |
| [optional-return](../../docs/language-rules.md#optional-return) | 2 | [ThorControl.early](../../proofs/ThorControl.lean#L137) | X | P3 | Connect status propagation to named slots and cleanup. |
| [expr-extrema](../../docs/language-rules.md#expr-extrema) | 3 | [ThorExpr.extrema](../../proofs/ThorExpr.lean#L78) | X | P2 | Prove saved spread inputs remain valid through later operands. |
| [call-default](../../docs/language-rules.md#call-default) | 8 | [ThorLibrary.default_once](../../proofs/ThorLibrary.lean#L1034) | P4 | D4 | Resolve lifted environments and forwarded targets in argument order. |
| [call-type](../../docs/language-rules.md#call-type) | 25 | [ThorCalls.inferred_result](../../proofs/ThorCalls.lean#L356) | X | P4 | Match substitutions and overload identity before reusing summaries. |
| [call-query](../../docs/language-rules.md#call-query) | 4 | [ThorDispatch.query_exact](../../proofs/ThorDispatch.lean#L290) | P4 | P4 | Justify the absence of effects under nested compile-time queries. |
| [call-site](../../docs/language-rules.md#call-site) | 2 | [ThorFlow.supplied_once](../../proofs/ThorFlow.lean#L1168) | X | X | Preserve the exact origin through wrappers, specialization and overlays. |
| [fn-input](../../docs/language-rules.md#fn-input) | 3 | [ThorCheckedFn.caller](../../proofs/ThorCheckedFn.lean#L20) | P5 | P4 | Lift valid entries to all argument shapes and conditional use. |
| [fn-result](../../docs/language-rules.md#fn-result) | 6 | [ThorHandoff.all_live](../../proofs/ThorHandoff.lean#L26) | P3 | P4 | Tie every promoted result path to its source and resumed caller. |
| [fn-named](../../docs/language-rules.md#fn-named) | 2 | [ThorHandoff.obligation](../../proofs/ThorHandoff.lean#L42) | P3 | D3 | Carry named debts by correlated slot and continuation, including overwrite. |
| [fn-tail](../../docs/language-rules.md#fn-tail) | 6 | [ThorCertificate.tail_operands](../../proofs/ThorCertificate.lean#L210) | X | P3 | Prove the selected terminal expression publishes the right owners. |
| [fn-callback](../../docs/language-rules.md#fn-callback) | 5 | [ThorCalls.identity_at_dispatch](../../proofs/ThorCalls.lean#L349) | D4 | P4 | Justify all runtime targets, their input permissions and the nil edge. |
| [fn-specialize](../../docs/language-rules.md#fn-specialize) | 5 | [VetFn.graph_floor](../../proofs/VetCompose.lean#L118) | P4 | D4 | Derive specialization keys and validate induction across recursive groups. |
| [phase-run](../../docs/language-rules.md#phase-run) | 10 | [ThorCompute.decoded](../../proofs/ThorCompute.lean#L69) | X | P7 | Compare reconstruction with nested ownership and distinct destination storage. |
| [phase-policy](../../docs/language-rules.md#phase-policy) | 7 | [ThorEval.demand_identity](../../proofs/ThorEval.lean#L350) | X | P5 | Exclude unexecuted work and account for all required effects. |
| [phase-switch](../../docs/language-rules.md#phase-switch) | 4 | [ThorFresh.active](../../proofs/ThorFresh.lean#L177) | X | P6 | Match active source paths to the configuration used for the verdict. |
| [phase-cache](../../docs/language-rules.md#phase-cache) | 7 | [ThorReuse.valid](../../proofs/ThorReuse.lean#L79) | X | P7 | Compare warm, interrupted and fresh delivery under identical inputs. |
| [scope-owner](../../docs/language-rules.md#scope-owner) | 6 | [ThorUnwind.pushed](../../proofs/ThorUnwind.lean#L12) | P3 | L3 | Prove replacement and final cleanup with the recorded allocator. |
| [contract-check](../../docs/language-rules.md#contract-check) | 3 | [ThorClause.simulation](../../proofs/ThorContracts.lean#L363) | P4 | P4 | Derive summaries on both sides of a call, including indirect erasure. |
| [contract-read](../../docs/language-rules.md#contract-read) | 1 | [ThorDuties.read_only](../../proofs/ThorDuties.lean#L103) | L2 | P4 | Separate input-specific authority from another alias in the caller. |
| [contract-write](../../docs/language-rules.md#contract-write) | 1 | [ThorDuties.exact_path](../../proofs/ThorDuties.lean#L95) | L2 | P4 | Show live writable authority and owner preservation under reborrow. |
| [contract-exclusive](../../docs/language-rules.md#contract-exclusive) | 3 | [ThorContracts.no_sibling](../../proofs/ThorContracts.lean#L68) | P2 | P4 | Establish a complete overlap set and the actual end of the loan. |
| [contract-consume](../../docs/language-rules.md#contract-consume) | 2 | [ThorDuties.consumed](../../proofs/ThorDuties.lean#L116) | P3 | L3 | Extend successful path cleanup to conditional rows and defers. |
| [contract-take](../../docs/language-rules.md#contract-take) | 2 | [VetFlow.transfer_checked](../../proofs/VetProcedure.lean#L26) | P2 | P4 | Carry guarded invalidation through nested callers. |
| [contract-owns](../../docs/language-rules.md#contract-owns) | 2 | [ThorContracts.installed](../../proofs/ThorContracts.lean#L184) | P3 | P3 | Track the matched destination, old owner and failed installation. |
| [contract-drain](../../docs/language-rules.md#contract-drain) | 1 | [ThorStatic.drained](../../proofs/ThorStatic.lean#L74) | P3 | P3 | Relate loop effects to the checked drain over the actual ordered row table. |
| [contract-return-view](../../docs/language-rules.md#contract-return-view) | 3 | [ThorContracts.returned_view](../../proofs/ThorContracts.lean#L79) | L2 | P4 | Preserve authorized origins and caller retention through joined results. |
| [contract-return-owned](../../docs/language-rules.md#contract-return-owned) | 2 | [ThorDuties.no_view_transfer](../../proofs/ThorDuties.lean#L120) | P3 | P4 | Reconcile a fresh or taken result with disjoint caller owners. |
| [contract-guard](../../docs/language-rules.md#contract-guard) | 3 | [ThorDuties.guarded](../../proofs/ThorDuties.lean#L109) | P4 | P3 | Preserve result position and polarity through assignments and joins. |
| [contract-worker](../../docs/language-rules.md#contract-worker) | 5 | [VetWorkers.partition_disjoint](../../proofs/VetWorkers.lean#L245) | P4 | X | Check each submitted loan. General startup and scheduling remain separate. |
| [contract-shared](../../docs/language-rules.md#contract-shared) | 2 | [VetTickets.account](../../proofs/VetTickets.lean#L160) | P2 | X | Derive ticket operations. General concurrent interleavings remain separate. |
| [number-big](../../docs/language-rules.md#number-big) | 3 | [ThorDigits.nextDigit](../../proofs/ThorDigits.lean#L12) | X | P3 | Relate scratch and promoted backing to the same numeric result. |
| [attr-no-alloc](../../docs/language-rules.md#attr-no-alloc) | 2 | [ThorChecks.reachable](../../proofs/ThorChecks.lean#L62) | P4 | P4 | Derive all reached effects, including generated and SDK helpers. |
| [attr-unused](../../docs/language-rules.md#attr-unused) | 1 | [ThorDuties.declaration](../../proofs/ThorDuties.lean#L152) | X | X | Prove declaration identity and the full edit round trip. |
| [attr-ignore](../../docs/language-rules.md#attr-ignore) | 0 | — | X | P6 | Keep verdict and mandatory checks independent of optional suppression. |
| [vet-verdict](../../docs/language-rules.md#vet-verdict) | 1 | [VetVerdict.safe_exact](../../proofs/VetVerdict.lean#L66) | D6 | P6 | Produce source coverage from each accepted proof method and compose at calls. |
| [vet-edit](../../docs/language-rules.md#vet-edit) | 0 | — | X | X | Justify binding preservation, unrelated text and idempotence for all configurations. |
| [tool-errors](../../docs/language-rules.md#tool-errors) | 0 | — | X | P7 | Compare original fault, span and distinct normal and rejected outcomes. |
| [basic-import](../../docs/language-rules.md#basic-import) | 2 | [ThorLibrary.unique](../../proofs/ThorLibrary.lean#L104) | X | X | Resolve package identity across reexports and shadowing. |
| [basic-map](../../docs/language-rules.md#basic-map) | 2 | [ThorCollections.map_order](../../proofs/ThorCollections.lean#L9) | P4 | P3 | Prove per-target ownership and partial result cleanup. |
| [basic-pmap](../../docs/language-rules.md#basic-pmap) | 3 | [ThorSchedule.progress](../../proofs/ThorSchedule.lean#L18) | P4 | X | Bind supported jobs to result slots and account for fallback. All schedules need more work. |
| [basic-sort](../../docs/language-rules.md#basic-sort) | 2 | [ThorCollections.sorted](../../proofs/ThorCollections.lean#L36) | X | P4 | Check comparator effects and shallow ownership across reordering. |
| [basic-arena](../../docs/language-rules.md#basic-arena) | 1 | [ThorCollections.scoped_arena](../../proofs/ThorCollections.lean#L95) | P2 | P3 | Derive linked arena and management storage from each allocation path. |
| [basic-clone](../../docs/language-rules.md#basic-clone) | 1 | [ThorCollections.topology](../../proofs/ThorCollections.lean#L77) | P2 | P3 | Connect typed graph edges to the existing scan, clone and cleanup proofs. |
| [basic-hash](../../docs/language-rules.md#basic-hash) | 1 | [ThorCollections.hash_chunks](../../proofs/ThorCollections.lean#L101) | X | X | Connect logical representations to the native library on each target. |
| [basic-zip](../../docs/language-rules.md#basic-zip) | 1 | [ThorCollections.zip](../../proofs/ThorCollections.lean#L47) | L2 | P2 | Tie mixed subviews to their originating allocations and permissions. |
| [basic-reduce](../../docs/language-rules.md#basic-reduce) | 2 | [ThorCollections.status](../../proofs/ThorCollections.lean#L111) | X | P4 | Derive helper effect contracts on success and error. |
| [emit-readonly](../../docs/language-rules.md#emit-readonly) | 1 | [ThorOrigins.promotion](../../proofs/ThorOrigins.lean#L111) | X | P2 | Relate static storage to materialized access rights. |
| [emit-resources](../../docs/language-rules.md#emit-resources) | 2 | [ThorOrigins.rebase](../../proofs/ThorOrigins.lean#L48) | X | X | Preserve identity across source roots, overlays and resource dependencies. |
| [emit-private](../../docs/language-rules.md#emit-private) | 4 | [ThorPackage.frame](../../proofs/ThorPackage.lean#L608) | P4 | P4 | Relate capture environment, scope and generated helper exits. |
| [emit-conversion](../../docs/language-rules.md#emit-conversion) | 1 | [ThorValues.rounding](../../proofs/ThorValues.lean#L26) | X | P2 | Preserve representation constraints for typed memory access. |
| [emit-assignment](../../docs/language-rules.md#emit-assignment) | 3 | [ThorExprCapture.actual](../../proofs/ThorExprCapture.lean#L43) | P2 | L2 | Follow all captured destinations as later operands change the base. |
| [emit-policy](../../docs/language-rules.md#emit-policy) | 1 | [ThorChecks.inherited](../../proofs/ThorChecks.lean#L31) | P5 | P5 | Justify the effective checks for every internal access. |
| [emit-sdk](../../docs/language-rules.md#emit-sdk) | 1 | [ThorOrigins.suffix](../../proofs/ThorOrigins.lean#L20) | X | X | Link SDK mirror and transitive package identities to native declarations. |
| [emit-tracing](../../docs/language-rules.md#emit-tracing) | 1 | [ThorTrace.keys](../../proofs/ThorTrace.lean#L28) | X | X | Verify debug hooks, source maps and initialization in every profile. |
| [emit-certificate](../../docs/language-rules.md#emit-certificate) | 7 | [ThorWhole.sound](../../proofs/ThorWhole.lean#L197) | X | P7 | Associate the right observed decisions with each specialization and delivered file. |

**index-sequence/representation · D2.** Carry layout and width in the access relation for string bytes, maps, enums and pointers. Native arithmetic and inherited indexing semantics remain separate. This is the only third obligation.
