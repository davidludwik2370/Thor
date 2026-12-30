# Ownership, cleanup and exits

[Memory roadmap](memory-roadmap.md) · [Lean sources](../practical/cleanup/) · [Recorded statements](../practical/cleanup.json) · [Replay](../practical/cleanup_proof.py)

## Result

For a checked activation in the model, each named allocation on every
normal exit has one of two fates. Its current generation is released
exactly once, or the caller receives a live whole owner through an actual
result path. A relocation ends the old generation and carries the debt
to its successor. Two names for the same allocation share its physical
release. This is [Settlement.exactlyOnce](../practical/cleanup/CleanupSettlement.lean).
It requires a fresh entry heap with a positive generation counter, an
accepted invariant, a reached binding and a normal return. A successful
finite check supplies the invariant.

For example, the test program allocates A and B. One branch selects A
and defers releasing B. The other selects B and releases A immediately.
Both reach the same return. [LoopChecks.opposite](../practical/cleanup/CleanupLoopChecks.lean)
proves that both executions exist, with exactly the specified end and
survivor on each. [Changing just the second branch](../practical/cleanup/CleanupCaseChecks.lean)
to pay the wrong owner, omit payment, pay twice or read the retired owner
invalidates the check. A single observed history never discharges the
other branch.

## What is checked

1. **Entry and choices.** Start at a resolved control state with no local
   debts, with valid caller inputs and storage identities as in
   [Stage 2](storage-proof.md). No preexisting local owner may be hidden
   in the initial store. The concrete machine derives access routes and
   binding events from the actions. `Program.complete` reduces every choice
   to zero or one, with one visit at deterministic nodes. A different
   machine must supply its labels and prove its choice coverage. Relating
   those labels to the source is a separate obligation.
2. **Scope and order.** The [control rules](../practical/cleanup/CleanupOrder.lean)
   push registrations only when reached. On exit, the current stack issues
   its actions newest first. Normal fallthrough and matching continue run
   the loop post after the iteration drains. A break consumes its matching
   target. Return bypasses pending statements while unwinding outer frames.
   Scoped cleanup captures the allocator and resolves the slot at cleanup.
   A saved value survives later rebinding. A named result is reread after
   cleanup. A deferred action cannot redirect a frozen return.
3. **All prefixes.** [Review.check](../practical/cleanup/CleanupReview.lean)
   checks attempted accesses, captured tickets, changes to private storage
   and the debt update at each step. Restoring the caller heap at exit
   alone would conceal earlier mutations. Unknown instructions, missing
   flags, failed operations and exhausted fuel fail the check. A trap
   ends a checked prefix without fabricating a normal return or promising
   leak freedom. An invariant over the configuration **and** the debt list
   may instead justify unbounded repetition. [Review.pureBody](../practical/cleanup/CleanupInvariant.lean)
   requires an inhabited entry set and closure under every choice at every
   invariant state. A regression proves an arbitrary number of reads on
   that basis while the finite checker refuses the same loop.
4. **Return.** The checker compares the proposed caller against the actual
   final callee state and original entry. It checks every result occurrence
   both ways, including nested references, matching type, bits, offsets,
   live ownership, distinct destinations and the exact new object and
   ticket lists. This derives `Safety.correct` and `Functions.ReturnFrame`.
   Anonymous scratch needs no named payment. It must remain valid until
   the last use and cannot leave a new unreferenced block in the caller.
   A borrowed window cannot pay an ownership obligation. The pure case
   requires internal storage. The separate procedure rule can return a
   taken input after a matching active transfer and revocation.
5. **Containers and contracts.** An edit needs valid pre- and post-edit
   tables, an exact positional edit and a match between displaced and
   added entries and the running ledger. Settlement is derived over the
   remaining execution. A guarded insertion checks both recorded arguments
   and the final table, including membership, distinctness and authority.
   A dynamic table built from admitted allocator responses exposes just
   the initialized prefix, including after refusal. With no backing there
   can be no installed row. Draining a decoded owned row table leaves the
   outer block with its caller. A successful consume also ends that outer
   block last. An inactive consume ends neither. Separate theorems cover
   arena construction, shallow key lifetime and fixed-width graph
   traversal. The graph argument requires the recorded physical links.
   It preserves an explicit failure alternative.

## Boundaries

These are local mathematical results. Some compiler-accepted paths are
still outside the proved domain.

* The control program uses resolved slots, labels, selected actions,
  statuses and atomic deferred actions. It does not infer source bindings,
  lower whole expression trees, or discover which callbacks may run.
  The witnesses begin at explicit configurations. They supply no claim
  about the language accepted by the shipped command.
* The concrete activation uses eight-byte references, explicit rows and
  byte blocks. Its replacement action allocates a new payload. The separate
  list construction proof covers prefix preservation on growth. Typed
  repetition and numeric results require the given input representation.
  The proofs concern lifetime and preservation of bytes, not arithmetic.
* Publication checks an ordered caller table. The concrete constructor
  handles finite acyclic result paths, forwarding distinct owners or
  copying per occurrence. It refuses cyclic owned returns. The independent
  graph-copy and disposal proofs cover sharing and cycles in a recorded
  graph, subject to the traversal and memory premises. Borrowed set keys
  require live backing through the modeled releases.
* Contract proofs here use a resolved frame, its status, actual tables or
  a checked row procedure. They do not infer the entire call graph, prove
  every frame came from a particular source call or establish a complete
  list of retained caller owners. Stage 4 needs that connection. Arbitrary
  nested calls, external effects, threads, general invariant synthesis and
  production checker correspondence remain outside this result.

## Replay

Run `python3 -m verification.practical.cleanup_proof recorded` to check
the evidence and source fingerprints. Use `python3 -m verification.practical.cleanup_proof check`
to rebuild dependencies and replay Lean. The release proof tier reuses
its freshly built dependencies and compares the new results to the pin.
The record includes the complete printed types, axiom dependencies,
module hashes and links below. Only the existing Lean foundations
`propext`, `Classical.choice` and `Quot.sound` are allowed.

The 114 kernel declarations comprise 105 general results and nine concrete
proofs. The 25 labeled executable checks and the independent finite
comparisons are separate evidence. The Python oracle computes the owner
that must survive from the original choices and indexed writes. It checks
every labeled outcome, including order and multiplicity.

| Family | Accepted | Refused | Total |
| --- | ---: | ---: | ---: |
| Branch pairs with immediate or deferred payment and early or shared exits | 64 | 960 | 1,024 |
| Saved and named slots with a deferred overwrite | 8 | 24 | 32 |
| Indexed assignments, collisions and missing slots | 66 | 798 | 864 |
| Temporary, binding, alias, relocation, read and return combinations | 22 | 42 | 64 |
| **Total** | **160** | **1,824** | **1,984** |

## Stage 1 handoffs

Each row identifies the Stage 3 contribution to a broader obligation.
The classes come from the [original inventory](memory-inventory.md).
The checker requires a general theorem and a separate control for each
row. The table does not reclassify the broader language obligations.

| Item | Class | Checked results | Control | Proved scope |
| --- | --- | --- | --- | --- |
| `eval-order/interaction` | P3 | `Program.beforeExit Values.operand` | `TransferChecks.revoked` | At every attempted use, demand the retained generation and epoch. |
| `eval-choice/interaction` | P3 | `Order.selected Program.complete Review.choices` | `Cases.rejects` | Check both possible arms. A resolved skipped term emits no registration. |
| `eval-exit/extent` | P3 | `Order.jump Order.leave Review.end_state` | `ExitChecks.early` | Return unwinds the reached frames and bypasses later statements. |
| `eval-exit/interaction` | P3 | `Witness.both Settlement.exactlyOnce` | `LoopChecks.opposite` | Witness both histories, each with its own survivor and release. |
| `eval-defer/extent` | L3 | `Order.registered Order.order Order.lifo` | `ExitChecks.order` | Only reached registrations enter the stack. Execute newest first. |
| `eval-defer/interaction` | P3 | `Program.snapshot Order.leave Publication.inventory` | `ReturnChecks.delayed` | A saved value and a named slot have different read times. |
| `storage-clean/extent` | P3 | `Settlement.linear Settlement.exactlyOnce Settlement.actuallyReleased` | `Cases.rejects` | Every charge at a normal exit has an actual release or an endable output. |
| `storage-clean/interaction` | L3 | `Settlement.binding Settlement.aliases Review.ledgerAt` | `TransferChecks.revoked` | Aliases share a physical end. A relocation changes the generation owed. |
| `expr-array/interaction` | P3 | `Rows.construction Rows.once` | `RowChecks.tableOrder` | Release the initialized row prefix, then the independently owned backing. |
| `expr-ternary/interaction` | L3 | `Order.selected Review.advance` | `ExitChecks.early` | Only the chosen branch updates the account of that execution. |
| `expr-repeat/interaction` | P3 | `Values.repeated Values.operand Values.scratchGone` | `RowChecks.tempUse` | Combine checked extent with preservation through last use and scratch removal. |
| `loop-typed/interaction` | P3 | `Order.iteration Review.pureBody Settlement.exactlyOnce` | `ExitChecks.post` | Drain the current iteration before the post on a matching continue. |
| `format-life/extent` | P3 | `Program.scratch Program.charge Values.scratchGone` | `TransferChecks.anon` | Distinguish anonymous buffers from later named bindings. |
| `format-life/interaction` | L3 | `Values.bytes Publication.releasable` | `RowChecks.tempUse` | Retain the output bytes in whole fresh caller storage. |
| `collection-build/interaction` | P3 | `Rows.unallocated Rows.construction Rows.appendOuter` | `RowChecks.tableOrder` | Only successful additions extend the cleanup list, even across retries. |
| `collection-set/interaction` | P3 | `Retained.combineKeys Retained.afterRelease` | `HandoffChecks.keyLifetime` | Keys retain the original backing epoch exactly across disjoint releases. |
| `switch-result/interaction` | P3 | `Program.component Program.snapshot Publication.coveredLeft` | `ReturnChecks.delayed` | Check each saved result path against the post-cleanup caller. |
| `switch-skip/interaction` | P3 | `Program.untouched Program.finalWrite Custody.edited` | `TransferChecks.assignment` | Skipped destinations perform no write. Prior owners remain charged. |
| `switch-compare/interaction` | L3 | `Order.switchExit Order.lifo` | `ExitChecks.stop` | Drain before matching a break and pass unmatched labels outward. |
| `optional-list/interaction` | L3 | `Order.selected Program.position` | `TransferChecks.assignment` | Fallback selection preserves positional blanks and the selected effects. |
| `optional-return/interaction` | P3 | `Program.status Program.noRedirect Program.snapshot Order.leave` | `ReturnChecks.status` | A resolved status and the result slots travel through early exit. |
| `fn-result/extent` | P3 | `Publication.inventory Publication.equivalent Publication.survivor Publication.releasable` | `ReturnChecks.tampering` | Match all root and nested references both ways and exclude extra caller storage. |
| `fn-named/extent` | P3 | `Review.named Settlement.exactlyOnce` | `TransferChecks.anon` | Require settlement for each reached binding on every normal exit. |
| `fn-named/interaction` | D3 | `Review.ledgerAt Custody.edited Settlement.binding` | `ReturnChecks.overwritten` | Replacing a held slot cannot forgive the previous generation. |
| `fn-tail/interaction` | P3 | `Review.returned Program.activation` | `LoopChecks.finiteBody` | The same checked exit applies after a resolved terminal expression. |
| `scope-owner/extent` | P3 | `Program.scopedCapture Program.lastSlot` | `TransferChecks.scoped` | Register the allocator, then release the current slot with that allocator. |
| `scope-owner/interaction` | L3 | `Order.registered Settlement.exactlyOnce` | `ExitChecks.order` | Follow slot replacement, aliases and reached defers to actual ends. |
| `contract-consume/extent` | P3 | `Rows.conditional Rows.once` | `RowChecks.tableOrder` | Consume rows followed by the outer owner on success, neither on failure. |
| `contract-consume/interaction` | L3 | `Rows.conditional Handoff.sameResult` | `RowChecks.plan` | Use the path's actual status after ordinary or deferred outer cleanup. |
| `contract-owns/extent` | P3 | `Handoff.installed Program.installed` | `HandoffChecks.addition` | Require the selected source and destination, exact appended owner or unchanged list. |
| `contract-owns/interaction` | P3 | `Custody.edited Custody.continuation` | `TransferChecks.taken` | Follow displaced and installed obligations through the actual remaining execution. |
| `contract-drain/extent` | P3 | `Rows.actual Rows.once` | `RowChecks.tableOrder` | Read the ordered owned table and retain its separately endable outer block. |
| `contract-drain/interaction` | P3 | `Rows.actual Rows.appendOuter` | `RowChecks.plan` | Keep the outer release separate from the row loop. |
| `contract-return-owned/extent` | P3 | `Handoff.owned Publication.releasable` | `HandoffChecks.taken` | Allow a fresh result or an actual active take with revocation and caller separation. |
| `contract-guard/interaction` | P3 | `Handoff.sameResult Handoff.installed Program.polarity Program.dispatch` | `HandoffChecks.origin` | Match the copied status, result slot, revision, activation and polarity. |
| `number-big/interaction` | P3 | `Values.bytes Publication.equivalent` | `ReturnChecks.tampering` | Preserve the numeric representation of reference-free backing and root payload. |
| `basic-map/interaction` | P3 | `Rows.construction Rows.once` | `RowChecks.tableOrder` | Settle a partial sequence of owned outputs after any admitted element step. |
| `basic-arena/interaction` | P3 | `Rows.regions Rows.once` | `HandoffChecks.arena` | Include the manager and every block in the recorded region. |
| `basic-clone/interaction` | P3 | `Retained.copied Retained.disposal` | `ReturnChecks.repeated` | Retain shared identity in a graph copy and free each reached physical cell once. |
