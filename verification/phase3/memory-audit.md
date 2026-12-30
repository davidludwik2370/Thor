# Stage 1 · Memory safety proof audit

[Roadmap and revised estimates](memory-roadmap.md) · [Per-rule review](memory-inventory.md) · [Tracker](../../docs/validation/translation-progress.md)

**Recommendation.** Keep the existing source heap and access semantics. Connect
the smaller checkers to those definitions one operation at a time. Start with
a view into an array of owned rows. Growing the array may invalidate a view of
its backing while the separately allocated row remains live. A proof that
expires both rejects valid programs. A proof that preserves both misses a
required check. The existing row proof gives a concrete reference for
the first test. The new work is showing that a joined checker state
represents those same paths before and after the resize.

## What the counts mean

The [rule inventory](../../docs/validation/translation-coverage.md) has
**437 scoped results out of 626 obligations**. Of these 437, 294 have a replay
link and 206 have a composition link. Those sets overlap. A link identifies a
test or theorem within the stated scope. The 189 remaining obligations are
broader questions. Each of 94 rules has one for its full extent and one for its
interactions. Sequence indexing has an additional representation requirement.
These are planning entries, not 189 unfinished Lean proof bodies.

I classified each entry by **the first missing piece for memory safety**.
The [94 rows](memory-inventory.md) link existing theorems and record the
rationale. Several contributions may be necessary for one item.

| First task | Items | Example |
| --- | ---: | --- |
| Lift an existing argument | 18 | Preserve view permissions through another projection |
| Establish missing premises or connect existing models | 101 | Prove that every emitted specialization was checked |
| Add a relation or operation before proving the link | 10 | Represent a dynamic choice of owner, slot and deferred action together |
| Separate work | 60 | Migration reflection, arbitrary scheduling and equivalence of source edits |

These judgments prioritize work. Even the 129 with a safety contribution
include non-memory requirements. Counting one obligation per row would
also understate vet's cost. Its two verdict obligations concern every
reachable program operation.

The audit checks all rule references. The more detailed premise review
focuses on `fn-*`, `storage-*`, `contract-*`, `scope-owner`, `eval-*` and
`vet-*`. Those **30 rules** have 125 scoped results, 75 with replays and
48 with composition links. Of their 314 distinct linked theorems, 198
have at least one proposition among their elaborated parameters. Across
the entire inventory the corresponding figures are 1,028 of 1,608.
This is a review aid only. For example, the type of `graph_floor` has
no proof parameter, but its conclusion is about a particular graph
checker. A theorem with an explicit hypothesis can be fully usable once
another lemma constructs its evidence. No probability of correctness
follows from any of these ratios.

The [separate practical inventory](../practical/selected.md) contains
168 general results and 62 instance or control declarations. These include
[48 general ownership lemmas and 24 controls](../practical/ownership.md).
They supply useful intermediate arguments without changing the rule counts.
The four rules with zero credited scoped results are `program-migration`,
`attr-ignore`, `tool-errors` and `vet-edit`. They still have tests or
definitions elsewhere. In particular, [JointEdit](../practical/proofs/JointEdit.lean)
does not give a universal edit-preservation theorem.

### Four revisions after reviewing the secondary models

The first pass identified 14 potential definition gaps. These four already
have close enough representations to try a connecting proof first, bringing
that count to ten. This changes the work estimate without changing a single
proof status.

| Open item | Reuse | First missing premise |
| --- | --- | --- |
| Set extent | [Keys and duplicate insertion](P3GeneralSourceSets.lean), [table aliases](P3GeneralTable.lean) | Relate the selected key and original backing to the actual update and borrowed lifetime. |
| Arena extent | [Arena.exactCleanup](P3ArenaHeap.lean) | Derive the linked resource list for each path and distinguish the stopped case from completed cleanup. |
| Clone extent | [Graph.deepclone](P3GraphContract.lean), [topology and sharing](P3GraphTopology.lean) | Connect all reachable typed edges to the scan and justify the branch that produces a copy. |
| Drain interaction | [checkedDrain and drainAliases](P3GeneralRowOwners.lean) | Produce the checked actions and the ordered owner table from actual loop effects. |

### Smallest additions worth trying

The ten D entries call for five shared pieces of evidence. This is a
design proposal, not a claim that a different proof could never reuse
another existing definition.

| Stage | Open items in the inventory | Additional relation to try |
| --- | --- | --- |
| D2 | `storage-generation/interaction` | Relate all typed paths out of the current roots to represented generations, preserving reachable aliases even when there are cycles. |
| D2 | `storage-access/extent`, `expr-repeat/extent`, `expr-struct/extent`, `index-sequence/representation` | Relate a typed projection to its byte range, width, overlap and effective alignment. Require machine-size arithmetic to succeed before access. Reuse [relative offsets](P3GeneralSourceObjectRegions.lean) and [the byte repetition lemma](../practical/proofs/ExprRepeat.lean). |
| D3 | `fn-named/interaction` | Relate each continuation's pending actions, selected slot, old contents and saved result to the same owner's outstanding obligation. |
| D4 | `call-default/interaction`, `fn-callback/extent`, `fn-specialize/interaction` | Relate the captured environment and substitutions to every selectable target. Index recursive assumptions by that same entry and justify them on shorter execution prefixes. |
| D6 | `vet-verdict/extent` | Relate pending visits or a checked invariant to all source prefixes from startup. Keep alternatives distinct and expose any unrepresented prefix as incomplete. |

## Proof handoffs in dependency order

The proposed contracts below are work for the later stages. Each needs a
positive derivation and a separating case. A proof that begins by assuming
the desired source invariant would leave the main gap open.

### 2. Identity, lifetime and views

* [ThorRegions](../../proofs/ThorRegions.lean) proves nested view validity,
  exact checking of the **supplied** graph and expiration on replacement.
  [VetGenerations](../../proofs/VetGenerations.lean) handles logical moves.
  [ThorLive](../../proofs/ThorLive.lean) preserves alias identity under
  renaming. [OwnJoin](../practical/proofs/OwnJoin.lean) separates selected
  reads from whole-owner authority. Use these local lemmas directly.
* [Spec.Custody](P3GeneralSpecCustody.lean) already distinguishes optional
  backing, capacity and distinct owned rows. Its `reserve` assumes valid
  inventories on both sides and preservation of the row lookups. Its
  `replacement` already requires settlement of displaced owners. These
  are useful specifications. A checker still has to establish each fact.
* [Space.expires](P3GeneralReserve.lean) and [Space.frame](P3GeneralReserveFrame.lean)
  already separate the retired backing from a disjoint owned row.
  [Rows.afterGrowth](P3GeneralTraceRowSource.lean) even gets the old and
  new reads for each prior index from an accepted file replay and an
  identified relocation event. The next proof should produce the
  [Binding and Layout](../practical/proofs/OwnSource.lean) evidence from
  represented paths. In particular, a selected read does not justify
  the exact size, whole title and absence of loans needed for release.
* Prove a relation from typed, reachable heap paths to all represented
  slots, with units, offsets, alignment, initialized length, permission and
  lifetime. Keep the allocation generation separate from authority to
  transfer it. Derive projections and the frame for untouched storage.
  A zero-length live allocation and absent storage have the same extent
  in [ThorCheckedFn](../../proofs/ThorCheckedFn.lean) and different payload
  results. Require separate presence evidence where it matters.
* First checkpoint covers reuse, growth and refused growth, an unmodified
  sibling, a nested row, a stale outer view and an empty live header.
  Include a shallow alias omitted from the proposed graph. Keep the claim
  scoped until typed container edges, inline fields, shared nodes and
  cycles have a complete traversal or a justified conservative fallback.

### 3. Results, cleanup and exits

* [VetScope](../../proofs/VetScope.lean) expands fixed bindings in LIFO
  order after the path has selected its return. [VetFlow](../../proofs/VetFlow.lean)
  composes sound operations, including a loop argument. `Code` requires
  totality and soundness for its individual operations.
  [OwnIteration](../practical/proofs/OwnIteration.lean) preserves multiple
  exit classes under a body simulation. [ProductUnwind](P3GeneralProductUnwind.lean)
  already distinguishes the saved pair from cleanup writes given the
  component writes. Reuse these for order and grouping.
* [ThorContracts.scratch](../../proofs/ThorContracts.lean) accounts for
  supplied live, named and outgoing identities. [ThorHandoff.obligation](../../proofs/ThorHandoff.lean)
  proves occurrence of a named ticket. Occurrence alone cannot establish
  valid whole ownership. Require snapshot validity and the exact
  correspondence from result paths to the live owners of the same frame.
  [Custody.removed](../practical/proofs/OwnCustody.lean#L11) extracts an
  obligation from a replacement that already includes settlement.
* Derive every registration, overwrite, discharge and transfer from
  actual edges. Preserve correlations among selected slot, saved result,
  pending cleanup and remaining owner. Track separate debts for the outer
  container and owned rows. Check exactly once on each normal exit, including
  early returns. Check attempted operations before a trap, without inventing
  a return on that path. Separate named cleanup from scratch temporaries.
* Reuse [the named ledger](P3GeneralTraceDebts.lean) for recorded traces.
  [Settlement.functionExit](P3GeneralOwnerSettlement.lean) follows a name
  through relocation to release or a structurally reachable result given
  `Safety.correct`. Derive that premise from checking the activation.
  Do not count two aliases of one owner as two required releases.
* Test a shared return with opposite survivors, a registration skipped by
  one arm, a displaced owner and a returned slot changed by a defer.
  Swapping the paid owner or dropping one continuation must invalidate
  the corresponding proof.

### 4. Calls, callbacks and recursion

* [VetFn.graph_floor](../../proofs/VetCompose.lean) is an equivalence for
  a nonempty, budgeted, dependency-ordered graph. `linked` looks in the
  remaining entries. `callback_coverage` quantifies over the **given**
  target set. [VetCall](../../proofs/VetCall.lean) imports a scalar or
  one fresh positive-size owner across a read-only call boundary.
  [ThorRepeat](../../proofs/ThorRepeat.lean) covers arbitrary repetitions
  of memory-stable accesses. Neither general recursive state changes nor
  target discovery follow from this.
* [Functions.obligations](P3GeneralFunctions.lean) requires `Proper` and
  for pure functions `PureBody` at every reachable node. Its transitive
  effects and callback lemmas consume that evidence. Use the edge and
  signature types. Show independently that actual calls, including
  captured generics, forwarded callbacks and default expressions, have
  matching resolved entries and that entry assumptions hold at each use.
* [Source graph](P3GeneralSourceGraph.lean) covers recorded call edges
  after successful assembly. [Callback copies](P3GeneralCallbackBinding.lean)
  preserve targets and [checkedNil](P3CallbackProofs.lean) distinguishes
  a guard trap from an attempted nil call. [Joint.through_call](../practical/proofs/JointCall.lean)
  combines capture, specialization, a borrow and unwind. Its `Ready`
  requires the lookup, argument runs, body and cleanup evidence. Reuse
  that composition only after deriving those facts for the actual call.
* [Rust specialization selection](../../rust/src/fnsafety.rs#L763) starts
  with emitted roots and concrete bindings. The [recursive pass](../../rust/src/fnsafety.rs#L955)
  compares successive summaries. Equality of estimates is useful only
  with a proved inductive preservation step. Prove that step for recursive
  groups and every finite execution prefix, keeping unresolved summaries
  inconclusive. Use [ThorContracts.recursive](../../proofs/ThorContracts.lean)
  for normal returns once its body premise is derived.
* Distinguish a known header-only helper from an opaque callback. Require
  the former to avoid accessing the backing on every path. Check skipped
  versus attempted nil calls, two targets with the same signature, changed
  substitutions, a missing target in both lists and a non-stabilizing group.
  For supported independent workers require a proof of disjoint access and
  join or fallback. General concurrency is separate.

### 5. Checked functions

* [VetFn.safe_for_all_callers](../../proofs/VetFn.lean) derives a
  precondition for every valid caller of an accepted normalized body.
  It allows overlapping arguments. The body language includes branches,
  contained projections and allocation, use, release and return. A fresh
  allocation in `Pre` has positive size. [ThorCheckedFn.same_input](../../proofs/ThorCheckedFn.lean)
  already connects an accepted source and target to the *same* borrowed
  copy input in a restricted grammar. Reuse that pattern, rather than
  supplying unrelated checked and executed programs.
* [Safety.Proper](P3GeneralSafety.lean) includes `Vetting.Safe`.
  [Functions.PureBody](P3GeneralFunctions.lean) includes `Safety.Checked`,
  prefix frame preservation and a return frame. These are the **conclusions**
  to derive for every reachable checked specialization. Assuming either in
  an acceptance theorem would move the main claim into the hypotheses.
* Require entry coverage, a meaningful initial state and a simulation
  for every possible attempted operation. Show successful steps preserve
  the representation, rejected steps preclude acceptance, and terminal
  bounds, allocation or nil guards precede the protected operation.
  Account for all finite prefixes, even when an execution never returns.
  On normal return additionally derive a publication witness and validate
  every permitted publication against the same frame.
* [Replay.proper](P3GeneralTracePrefixes.lean) already derives `Proper`
  given a completed history and a linear execution through the fuel
  bound. [Caller.allPaths](P3RowSound.lean) uses a nonempty script list
  and a successful finish for each script. Reuse these base cases.
  Neither premise can be required of a diverging, branching function.
* Retain the [caller contract](../../docs/fn-memory-safety.md), including
  valid initialized inputs, stable borrows, no conflicting outside mutation
  and conforming callbacks. Check the guard behavior under assertion
  elision. Explicitly unchecked bounds remain outside this guarantee.
  Regression controls should include a safe exit beside an invalid
  intermediate operation, an invalid access before a non-returning edge,
  and a body with no represented entry. None may qualify by vacuity.
* Treat supported parallel helpers as a separate entry condition.
  [Assignment of jobs](P3GeneralSourcePMapTeam.lean) and
  [worker separation](P3WorkerProofs.lean) are reusable.
  [Parallel.sound](P3MapSafety.lean) derives safety for its local
  certificate, which explicitly declines some multi-job programs.
  Its command consequence needs implementation premises. Record every
  unsupported schedule even if the sequential projection succeeds.

### 6. Vet verdicts

* [VetVerdict.safe_exact](../../proofs/VetVerdict.lean) distinguishes
  exhaustive search, feasible failure and an alternative proof. The
  alternative is a Boolean in this layer. [Vetting.Evidence](P3Verdicts.lean)
  requires **three implications** from startup and the corresponding
  evidence to source safety or an actual failure. `invariantIff` allows
  the existence of an invariant to be derived from safety itself. Use the
  forward checker construction with `byInvariant`, never that converse
  as evidence for a new verdict.
* [Source.safe_report](../practical/proofs/OwnVerdict.lean#L46) turns a
  supplied invariant, entry and step proof into a sound safe report.
  Its `Checked` covers specific accesses and a present indirect target.
  This does not by itself justify the body that target selects.
  [Source.failed_report](../practical/proofs/OwnVerdict.lean#L62) needs a reachable prefix, the actual final operation
  and its source site. A lost permission, unresolved path or possible leak
  alone cannot justify failure.
* [Path.safe and Path.failure](P3VetEvidence.lean) give exact prefix
  criteria for a supplied machine. [Replay.exhaustion](P3VetQueue.lean)
  proves the 32-visit queue accounting, including the last blocked path.
  Relate visits to actual alternatives. A complete list of visits alone
  cannot establish that relation. The same file's `discharged` already
  takes `Standard.Correct`, so using it to prove the production vet
  command would be circular.
* In [the project driver](../../rust/src/memory_verdict.rs#L892) account
  for startup, every pending branch, early stop, feasibility and final
  startup validation. Independently justify each success route in
  [scalar::main](../../rust/src/memory_scalar.rs#L170), including clone,
  partition, statement and parameter-relative ownership paths. Their
  union needs a common source meaning. A successful suffix cannot retire
  an unvisited entry branch. Validate checked function summaries at the
  caller. An optional [candidate certificate](../../rust/src/memory_certificate.rs)
  cannot justify its own extraction.
* Require safe with status 0 only for full coverage, unsafe with 3 only
  with a feasible trace, otherwise undetermined with 0 and a reason for
  an unresolved analysis. Compile errors remain separate. Test a gap on
  the last path, an independently covered gap, an infeasible candidate,
  a witness with another gap, and a missing startup check. Keep cleanup,
  suppression and leak counts separate, as in `Vetting.leakIndependent`.
  Check an unseen allocation site and a missed release followed by a
  successful release. Never increase search limits to change an outcome.

### 7. Correspondence checks

Reuse the [ownership comparison](../practical/ownership.md),
[ordered calls and joint checks](../practical/selected.md) and the
[recorded disagreements](../practical/disagreements.md). Require a shared
request, source, options, selected target and observed files. Check
acceptance, original spans, emitted effects, guard order and execution
where defined. Include unchanged and perturbed cached inputs. Discriminate
a mismatched proof input even when the printed output is unchanged.
Keep observations unavailable from ordinary execution explicitly unobserved.

The earlier 42-case sample had 35 safe verdicts, one required rejection
and six inconclusive positives. Prioritize `inline-field-address`,
`row-spread` and `named-zip` for storage. Use `captured-call`,
`captured-run` and `query-parameter` for specialization and evaluation.
Pair each with a control changing exactly one premise. An unsupported
case stays open. This is a starting set for cross-checks, not the
definition of correctness.

## What this contributes to production

[Binding.exactSlots](b10/ProofHandoff.lean) establishes an equivalence
for fixed external meanings. One shared observer is chosen before the four
recipes and the providers. The [external binding](production-inventory.json)
is unset. Rust, Odin and deployment must have independently justified
meanings. Assuming a correct host or toolchain does not determine which
jobs Thor requested or which inputs it selected.

The first column enumerates the [ledger](audit/obligations.json) exactly
once. The [detailed duties](conditional-step-b.md#proof-inventory) remain
in force, including source validity, rejection and standalone delivery.

<!-- production rows -->
| Duty | How this plan helps | What remains |
| --- | --- | --- |
| `observer` | Use a fixed request and observed prefix for sample evidence. | Construct one total observer without depending on future replies. |
| `live.consistent`, `live.rust`, `live.odin` | Separate external work. | Establish jointly satisfiable provider laws and defined Rust and accepted Odin baseline behavior. |
| `link.built`, `link.loaded`, `link.defined` | Stage 7 can identify the binary and inputs compared. | Prove build identity, loading and defined execution on every covered request. |
| `link.observedRuns`, `link.services` | Compare traces and actual dependency snapshots. | Account for all allowed alternatives, physical progress and service replies. |
| `link.emitted`, `link.returned` | Check independent emitted effects and receipts. | Link all actual jobs, exits, delivered files and edits to that same execution. |
| `ordinaryDomain`, `commands.ordinary`, `commands.warning`, `commands.mandatory` | Small source witness work can proceed separately. | Construct the required baseline readings and paired outcomes for each command. |
| `coverage.read`, `coverage.grounded`, `coverage.literals` | Distinguish concrete paths and sites in the sample. | Give readings for all inputs, justify every origin and derive the whole literal family. |
| `coverage.classified`, `coverage.faults`, `coverage.agreement` | Stages 2–5 supply safety subjudgments, mandatory checks and path invariants. | Account for all readings, other faults, static divergence and observations. |
| `commands.valid`, `commands.build`, `commands.run`, `commands.locals` | Safety and observable delivery checks supply parts of preservation. | Prove general semantics preservation, nested local delivery, linkage and launch. |
| `commands.invalid`, `commands.rejected` | Compare safety refusals, original causes and absence of prohibited effects. | Prove all rejection routes including deferred paired checks. |
| `commands.vet` | Stage 6 targets the model soundness part directly. | Derive the actual source graph, executed analysis, findings, trace and status from the shipped invocation. |
| `commands.edits` | Preserve the separation of verdict and editing. | Verify configuration-wide equivalence and repeat application separately. |
<!-- end production rows -->

All 28 proofs and the observer remain open. None is retired by counting
model lemmas or agreeing on sampled compiler results.

## Reproduction and limits

The [review checker](../practical/memory_audit.py) reconciles the rule and
production tables with the current inventories. It also checks the ten
proposed definition gaps by rule, obligation and stage against the five
shared relations above.
Its optional premise check uses the reviewed Lean signatures. Its
[15 boundary examples](../practical/memory_checks.lean.in) test the existing
definitions, including an omitted alias, a missing callback choice,
an independent gap decision and an outstanding cleanup observation.
They introduce no new compiler behavior or proof assumptions.

From the repository root on this Mac, using the local release binary and
temporary Lean imports, run the following commands. The first checks the
review without recompiling proofs. The remaining commands recheck the
underlying evidence.

```sh
python3 -m verification.practical.memory_audit
mkdir -p dist/validation
out=$(mktemp -d "$PWD/dist/validation/memory-proof-audit.XXXXXXXX")
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust --premises "$out/premises.json"
python3 -m verification.practical.memory_audit --premises "$out/premises.json" --lean
python3 -m verification.practical.selected check
python3 -m unittest verification.practical.test_memory_audit \
    tests.test_practical_ownership.ProofControls tests.test_assertion_hygiene \
    verification.phase3.test_workbench.Register.test_production_declaration_matches_inventory \
    verification.phase3.test_workbench.Register.test_production_inventory_rejects_stale_evidence \
    verification.phase3.test_workbench.Register.test_production_handoff_keeps_external_selection_open \
    verification.phase3.test_workbench.Register.test_conditional_inventory_matches_the_reviewed_slots
python3 tools/translation_gate.py check
python3 -m verification.practical.measure check
```

The final two commands check the coverage floor and saved measurement
records. They do not rerun the release suite. The primary kernel audit
checks allowed axioms, declarations and theorem signatures in its own
module inventory. The practical run checks its selected lemmas and
dependencies separately. Neither imports the unfinished
[production template](production-theorem.lean.in) as proof. That draft has
29 `sorry` sites, one for the observer and one per production proof.

### Local results · 2026-12-28

The clean kernel run checked 73,380 declarations, including generated
declarations, and reproduced the 4,283 named theorem and 604 structure
signatures. All four generated Rust tables and the Odin guards matched.
The practical run reproduced its 230 declarations and the ownership grid
of 2,789 rows covering 1,224 source cases. All 15 boundary examples passed.
The rule, production, ownership and assertion-hygiene checks passed in
19 focused tests, including the four production inventory and handoff
tests in [Register](test_workbench.py). The coverage floor matched all
94 rules and 1,123 test links. The saved measurement check also passed.

The existing Mac release binary agreed on all **405** comparisons.
The 80 verdicts included 56 safe, 16 unsafe and eight undetermined.
The others checked 48 ownership, 36 cleanup, 77 composition and 164
worker cases. No disagreement was found in this sample. No compiler,
checker, runtime or search limit changed. The Windows PC was not used.

* Binary SHA-256 `3a4f91f2db6375c6f62279b894aa25cb9566a3e81a6f60afa2c119b984b10fc1`
* Practical proof inventory `667d521f9f4be0abe7139427d443f71d025d58f57524be5022f48131f891b05d`
* Local evidence under `dist/validation/memory-proof-audit/` includes
  `kernel.log`, `premises.json`, `selected.log`, `resume-controls.log`
  and `tests-resume.log`.
