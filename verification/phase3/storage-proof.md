# Storage, aliases and views

[Roadmap](memory-roadmap.md) · [Source](../practical/storage/) · [Kernel record](../practical/storage.json) · [Checker](../practical/storage_proof.py)

## What the result means

For a valid captured view with an in-bounds request, Lean proves that
the read remains authorized exactly when no operation on the path released,
relocated or transferred the captured allocation. This covers an arbitrary
finite legal segment of the source machine. The old authority cannot return
by reusing an address. Writes also require a mutable window and the lexical
permission for that route. These are facts about storage. They do not
establish that a function body is safe, a verdict covers all paths, or the
Rust implementation always constructs this evidence.

## Stage 1 handoffs

Each row identifies a first storage task from the [audit](memory-inventory.md).
Names below omit `Practical.Storage.`. P2 connects existing proofs, L2 lifts
a result to another context and D2 supplies a missing relation. Each row
links a scoped result to a regression control. A row can require additional
work at other stages. The broader inventory counts stay unchanged.

| Rule and scope | Class | Result | Control | Boundary |
| --- | --- | --- | --- | --- |
| `names-using/interaction` | P2 | Typed.field_exact Typed.embedding | TypeChecks.fabricated_offset | Follow resolved labels, offsets and successive nominal types through an embedding. |
| `storage-generation/extent` | P2 | identity_eq allocated handed revoked Trace.permanent Trace.title_rights | LoanChecks.role_change | Capture object, generation and optional transfer ticket independently of offset. |
| `storage-generation/interaction` | D2 | Aliases.traversal Aliases.covers Aliases.omitted Aliases.edge_read | GraphChecks.incomplete | Check every typed edge reachable from supplied roots, including cycles and shared nodes. |
| `storage-access/extent` | D2 | Typed.ready_iff project_safe Typed.typed_access | TypeChecks.malformed | Require present storage, initialized length, machine limit and alignment. |
| `storage-access/interaction` | P2 | Views.flatten Views.permission | LoanChecks.paths | Keep the original ticket and enforce reborrow and lexical rights separately. |
| `binding-immutable/extent` | P2 | Trace.lifetime Trace.title_rights Views.readonly | LoanChecks.no_end | Initialization supplies a live path. Read-only windows grant no stores or transfer. |
| `binding-immutable/interaction` | P2 | Views.permission Operations.wrote | TypeChecks.ordered | Select header or pointee authority from the access route. |
| `binding-slice/interaction` | L2 | Views.returned Views.joined | LoanChecks.future | Derive authorized origins and current rights after retained calls. |
| `expr-repeat/extent` | D2 | Operations.repeat_check Operations.repetition | TypeChecks.bounds | Establish byte product from the native division check, including empty strings. |
| `expr-concat/interaction` | P2 | Trace.operands old_view | Checks.grow_outcomes | Check all saved inputs after later effects and classify backing changes. |
| `expr-power/interaction` | P2 | Trace.destination | LoanChecks.lost_destination | Recheck the captured destination after evaluating the exponent. |
| `expr-struct/extent` | D2 | Typed.field_exact Typed.typed_access | TypeChecks.selection | Use the resolved field index and canonical record layout. |
| `expr-struct/interaction` | P2 | store_checked byte_effect pointer_effect | Checks.partial_store | Distinguish overwritten bytes from intact pointer metadata. |
| `index-sequence/representation` | D2 | portion_ok project_safe | Checks.geometry | Check logical index before scaling, then check the byte window and alignment. |
| `index-sequence/extent` | P2 | Trace.captured Trace.at_join branch_iff | LoanChecks.joined_loss | Each branch refers to its original evaluated place in the heap at use. |
| `index-view/extent` | L2 | portion_ok Views.flatten | Checks.products | Project nested portions with explicit counts, including zero-width elements. |
| `index-view/interaction` | P2 | custody retained_row resize_choice source_growth | Checks.row_retained | Derive the row read, owner layout and invalidation of the old backing. |
| `collection-build/extent` | P2 | Builder.next Builder.initialized Builder.prefix_slot | ContainerChecks.retry | Preserve initialized slots over arbitrary admitted appends and refusals. |
| `collection-set/extent` | P2 | Keys.changed Keys.shallow Keys.separate Keys.borrowed_key Keys.literal_keeps Keys.algebra_keeps | ContainerChecks.different_offsets | Follow actual inserted or removed representatives and retained key references. |
| `switch-skip/extent` | P2 | Operations.old_places Operations.last_writer | TypeChecks.ordered | Skips leave storage alone. Selected overlapping writes remain visible. |
| `expr-extrema/interaction` | P2 | Trace.operands Trace.permanent | LoanChecks.copied_after_move | Check saved spreads through operand side effects. |
| `contract-read/extent` | L2 | Call.names Call.read_or_write | LoanChecks.paths | Separate writes through an input from those through a different alias. |
| `contract-write/extent` | L2 | Call.retain Call.provided Call.read_or_write | LoanChecks.paths | Check every writable part and preserve its generation through the body. |
| `contract-exclusive/extent` | P2 | Call.exclusive Call.checked_inputs Call.uncontested Call.duration_exact Call.last_use | LoanChecks.matching | Inspect rows, retained contents, outstanding loans and later conflicts. |
| `contract-take/extent` | P2 | Call.guarded Trace.permanent | LoanChecks.guarded_edges | On a matching outcome require a transfer to the successor. Keep title on refusal. |
| `contract-return-view/extent` | L2 | Views.returned Views.view_promise Views.joined Call.last_use | LoanChecks.future | Carry a source per arm and check later competing uses including reborrows. |
| `contract-shared/extent` | P2 | Tickets.physical Tickets.lifecycle Tickets.usable_pins Tickets.closed_guard | ContainerChecks.sharing | Derive lifetime under serialized ticket operations. |
| `basic-arena/extent` | P2 | Regions.linked Regions.drain Regions.cleanup | ContainerChecks.drained | Derive titles for management and retained blocks at the final scope exit. |
| `basic-clone/extent` | P2 | Aliases.physical_path Aliases.clone_cells Aliases.dispose_aliases | GraphChecks.two_types | Require recorded pointer edges to connect typed reads to physical traversal. |
| `basic-zip/extent` | L2 | Typed.zip portion_ok | TypeChecks.zipped | Pair every requested lane with its input region and permission. |
| `basic-zip/interaction` | P2 | Trace.operands Typed.zip | TypeChecks.zipped | Inputs must remain valid after later argument effects. |
| `emit-readonly/interaction` | P2 | Views.readonly Views.permission | TypeChecks.constant | Preserve physical immutability independently of the permission on the binding. |
| `emit-conversion/interaction` | P2 | Typed.typed_access | TypeChecks.representation | Require nominal identity and width of the resolved representation. |
| `emit-assignment/extent` | P2 | Trace.destination Operations.old_places | LoanChecks.lost_destination | A moved destination is invalid even if the old bytes remain readable. |
| `emit-assignment/interaction` | L2 | Operations.last_writer pointer_effect | TypeChecks.ordered | Compute the effect of every selected write in order, including repeats. |

## Entry conditions and limits

Consider a list of independently allocated rows. A view of the list's
backing and a borrowed row initially both read successfully. If additional
capacity fits or the allocator refuses, both remain readable. If growth
moves the backing, only the new header can reach the row through the list.
The saved row view itself can still read the row. It cannot free it.
A transfer of the row can revoke that view even if the address stays
unchanged. These observations use one heap.

### Source paths and branch reads

* [Identity](../practical/storage/StorageIdentity.lean) uses the object,
  generation and optional ownership ticket. Offsets distinguish places
  within that lifetime. An object with no ticket still has to exist.
  The inventory comes from the heap's base objects. Copying a reference
  never refreshes its ticket.
* [Trace.step](../practical/storage/StorageHistory.lean) follows a legal
  source-machine move from a heap with a fresh generation counter.
  [Trace.captured](../practical/storage/StorageSequence.lean) iterates this
  fact over any finite legal segment. It starts with a live view and a
  request within its saved extent. Allocation, loads, stores and unrelated
  effects preserve its lifetime. Release, relocation or transfer of its
  allocation permanently invalidates that saved authority on the path.
  A destination also needs a mutable window and lexical permission.
  An illegal operation supplies no successful step.
* [Trace.title_rights and Trace.at_join](../practical/storage/StorageRights.lean)
  derive the ownership checker’s binding and layout for an initially
  releasable whole owner, and the size bound for an initially active view.
  A read alone cannot establish a whole owner. For each matching branch
  the caller supplies a legal history with its own entry and actual exit
  heap. The read check requires a matching branch and preservation on
  every matching history for either grouping policy. An empty group or
  one stale member fails. Completeness of the list is a separate obligation.

### Places, updates and containers

* [Typed access](../practical/storage/StorageTyped.lean) starts with a
  resolved type and field table, labels, machine limit and base alignment.
  The checks require presence and an initialized extent within the window,
  check indices before scaling and recompute the selected representation,
  field offsets and alignment. A failed selection produces no projected
  authorization. Nested views retain the ticket. Zip checks each lane.
  [Ordered updates](../practical/storage/StorageOperations.lean) use
  saved places and the last selected writer. Skips preserve earlier bytes.
  A partial overwrite can invalidate pointer metadata. The repetition
  size check includes the empty operand.
* [Reserve](../practical/storage/StorageResize.lean) starts from a backed
  value when the old header exists. [The checkpoint](../practical/storage/StorageCheckpoint.lean)
  separates reuse, refusal and relocation. For an accepted source replay
  with a relocation event it derives old and new header observations for
  every prior row. [Builder prefixes](../practical/storage/StorageBuilder.lean)
  require a valid initial builder, an independently owned incoming row
  and an admitted allocator response on each attempt. In this layout
  each slot takes 16 bytes. A refusal keeps the prefix and incoming
  title. A successful append installs the successor and revokes old
  authorization. Earlier successes remain committed.
* [Graph traversal](../practical/storage/StorageGraph.lean) checks a finite
  collection of typed locations against supplied roots, object layouts
  and outgoing edges. A cycle can revisit a node. Shared addresses with
  different types still require their own visits. Missing reachable edges,
  unsupported layouts or exhaustion during discovery supply no certificate.
  Traversal cannot renew a saved ticket. [Clone and disposal](../practical/storage/StorageClone.lean)
  require a fixed-width image and recorded pointer provenance for edges
  leaving the image. A source fault cannot count as a successful copy.
* [Set operations](../practical/storage/StorageSets.lean) use the source
  comparison and actual retained representatives. Shallow aliases at the
  same place see the update. Two fields at different offsets share a
  lifetime but retain separate contents. For literals, changes and set
  algebra, backing evidence for the input keys gives backing evidence for
  the retained keys in the same heap. This checks reference liveness and
  saved tickets. The validity of the key bytes is a separate premise.

### Loans, regions and shared storage

* [Input checking](../practical/storage/StorageDemands.lean) pairs a
  complete supplied input list with read, write or exclusive demands in
  both directions. It requires the matching legal body segment and
  unconditional demands. The combined exclusive check accepts flat
  inputs with no rows. Its isolation test also examines the other inputs’
  rows and retained windows. Missing input observations, unsupported
  demands and conflicting access fail the relevant checks. [Loan duration](../practical/storage/StorageLoans.lean)
  uses the supplied future uses. [Returned views](../practical/storage/StorageViews.lean)
  need a surviving origin on the corresponding arm. For conditional
  transfer without a destination, the caller supplies the matching guard,
  actual reissue and successor output on success, or an unchanged owner
  on refusal. The result derives the transfer contract and stale reads.
* [Arenas](../practical/storage/StorageArena.lean) start empty on a fresh
  heap. Each granted manager or retained block has a fresh claim. A block
  requires a manager and refusal changes nothing. The final drain covers
  the modeled stack of managers at depth one on return or at the end of
  the scope. It releases their blocks and preserves unrelated lifetimes.
* [Shared tickets](../practical/storage/StorageTickets.lean) start with
  one releasable payload and the initial ticket book. For any serialized
  event list a remaining pin keeps that payload alive. Without a pin
  there is exactly one destruction and all its old views fail.

## Accepted compiler paths still outside these proofs

1. Stage 3 must obtain the complete set of exits from code, including
   loop back edges, partial scope exits, cleanup order and surviving
   results. Leak reporting remains separate from access safety.
2. Stage 4 must derive call inputs, targets, guards and returned owners
   from the program. This includes installed owners, multiple results,
   specializations, callbacks and recursion.
3. Stages 5 and 6 must establish the required entries and trace coverage
   from checked function acceptance and each successful vet route. There
   is no conclusion here about a path the compiler accepts after an
   unsupported operation, incomplete traversal or exhausted search.
4. Stage 7 compares the shipped implementation against these results.
   Resolver completeness, emitted Odin, general container layouts,
   concurrent schedules and foreign implementations are outside this
   storage theorem. The existing valid-input contract still applies.

## Reproduction

Run from the repository root.

```sh
python3 -m unittest tests.test_practical_storage
python3 -m verification.practical.storage_proof recorded
python3 -m verification.practical.storage_proof check
```

The first command exercises the audit and its rejection controls.
The second checks the pinned evidence against the source files. The
third rebuilds the dependencies and reruns Lean. The release check
with `with_selected=True` reuses the Phase 3 build and repeats the
storage check with at most two jobs, respecting a lower caller limit.

The record contains 166 theorem statements and their dependencies,
including 31 regression theorems. The dependencies use only Lean's
`propext`, `Classical.choice` and `Quot.sound`. There are also ten
executable guards. An independent Python calculation checks all 1,024
branch, 1,800 range and 128 write observations in order. These finite
cases complement the quantified proofs. To review a change, generate
a separate candidate with `candidate --out PATH` and inspect the source,
statements, dependencies and handoffs before replacing the record and pin.
