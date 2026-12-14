# Ownership checks and their proof boundary

[The Lean model](../../proofs/VetOwnership.lean) describes ownership after
the compiler has resolved names. A storage identity denotes one allocation
generation. A view records a set containing every possible origin. Copying
the view preserves its identity and its history of conflicting accesses.

## Checking one program

Ordinary `thor vet` reports access safety for the selected build. Read
leaks and cleanup budget stops separately. A `safe` verdict alone does
not certify the source with Lean.

For an additional check on the single-file subset below, save this
program as `main.thor` and run the commands from a built checkout.

```thor
package main

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int {
    return xs[1:]
}

main :: proc() {
    a ~:= make([]int, 4) or_panic
    b := tail(a)
    for i in 0..<len(b) { _ = b[i] }
    if b[0] == 0 { return }
    _ = a[2]
}
```

```sh
python3 tools/check_vet_source.py main.thor --ownership --certificate Ownership.lean
python3 tools/check_vet_source.py main.thor --ownership --verify Ownership.lean
```

The tool takes a private copy of the file. It compares the compiler's
resolved operations with a second reading of the syntax tree, including
the result promise at each call. It checks the source SHA-256 and the
verdict inputs. The same closed [program](../../proofs/VetReplay.lean)
then goes through the extent and ownership checks. An evaluator selects
positive cases. Lean's kernel must reduce each positive claim before the
tool writes a certificate. Verification rebuilds the proof from the source
and compares text. It never executes the submitted certificate.

**What a successful ownership certificate establishes.** Given faithful
translation and the runtime assumptions below, the checked program
satisfies all of these properties.

* The startup and coverage inputs justify a safe verdict under the
  [decision rule](../../proofs/VetVerdict.lean).
* Every modeled element access that passes the bounds check is inside
  a live allocation. Slicing stays within the original storage.
* No modeled path can use a retired generation or release a borrowed
  slice. All normal exits leave no outstanding modeled allocations.
* A checked helper preserves the caller's live allocations. It returns
  a live borrow of its argument or transfers exactly one fresh whole
  owner, as promised. The check includes deferred cleanup.

A missing cleanup can prevent this certificate even for a memory-safe
program. Conversely, a failed check can be a limitation of the model.
Use `thor vet --unverified` for an explanation of the ordinary verdict.

### Admission limits

The starting point is the [ordinary buffer subset](../vet-capabilities.md#checking-a-source-file).
Use one ASCII file without comments, imports, directives or unrelated
attributes. Use positive literal-size `make([]int, n) or_panic` or
`make([]u8, n) or_panic`, simple aliases, literal slice endpoints, checked
element accesses, scoped bindings and `defer delete(name)`. Supported
branches, switches and range loops keep their existing syntax and limits.
The checker can decline a loop whose continuing edge changes the entry
state. It never assumes that checking a few iterations suffices.

Use direct, nonrecursive, read-only helpers with one slice argument
and one slice result. They can use `[]$T` for the input and `[]T` for
the result. The supported annotations are
`@(contract={.read(xs), .return_view(xs)})` and
`@(contract={.read(xs), .return_owned})`, with the appropriate argument
name. Use an explicit return expression for this offline certificate.
Regular builds and vet also track an assigned named slice result through
a bare return, including the effects of deferred cleanup.
For a fresh owner, allocate it explicitly and
arrange for the caller to release it.

This mode intentionally keeps checking beyond a potential bounds trap,
treats even a full slice projection as a borrow and rejects writes inside
helpers. Main may write scalar elements. The adapter admits at most
1,024 syntax nodes, five forks and 16 expanded calls. These are offline
limits. The regular compiler and vet search limits are unchanged.

The certificate covers the program reached from `main`, not a universal
contract for every caller of an unused helper. Use the [checked function
mode](vet-checked-functions.md) for the supported pure functions and
callback choices. Shared cells, arbitrary record graphs, recursive calls,
`break` and `continue` have model-level rules beyond what this source
adapter can currently replay.

## What Lean checks

* [Allocation generations](../../proofs/VetGenerations.lean) distinguish
  new storage from an older allocation even at the same address. A move
  expires the former aliases. A projected loan lacks release authority.
  The root check applies to every concrete choice in a represented view.
* [Control flow](../../proofs/VetFlow.lean) includes a fault outcome,
  both branch alternatives, early exits and a relational loop semantics.
  The proof covers every finite iteration count using the entry invariant.
  Exit cleanup runs in reverse order. Every command has at least one
  modeled outcome, including the zero-iteration case of a loop.
* [Procedure composition](../../proofs/VetProcedure.lean) checks the
  returned header after defers and accounts for every live generation
  across the call. Dispatch requires a nonempty list of checked targets.
  The specialization theorem permits borrowing from a subset of the
  declared origins and requires distinct owners **after** substitution.
* [Shared tickets](../../proofs/VetTickets.lean) derive counters from
  outstanding tickets of one cell. Acquisition and release preserve the
  cell invariant on arbitrary finite histories. Releasing an alias cannot
  close a ticket twice. The last strong reference and guard determine
  the unique destruction point. Weak tickets cannot revive the cell.
  Lean emits the [guard predicates](../../runtime/shared/permissions.odin)
  used by the library.

### Supporting ownership lemmas

* A permitted access has a live origin for **every** represented choice.
  A joined view cannot be consumed as an owner. Retiring any candidate
  blocks a later use. A guarded transfer retires it on exactly the matching
  Boolean outcome.
* An overlapping access in a different borrow lineage prevents later use
  when either access is exclusive. This allows cleanup or reuse of the owner
  after the borrow's last use.
* An injective renaming that preserves liveness also preserves retirement.
  A matching heap on the possible roots preserves the access decision.
* A deferred cleanup leaves earlier exits unchanged and runs ahead of
  previous registrations on later exits. Each name in a successfully
  executed cleanup stack referred to live storage on entry and dead storage
  afterward. No two releases in a successful stack refer to the same
  allocation, even through aliases separated by other cleanups. The stack
  reads the environment at the exit.
* The branch rule composes two checked alternatives. For a loop, assume
  every fallthrough and continue edge reestablishes the invariant and every
  break and return establishes its required exit condition, after cleanup.
  Induction then covers every finite number of iterations, including zero.
  This is a partial correctness result. It makes no termination claim.

* Retiring a field invalidates aliases of that generation and preserves
  independent siblings. A live, distinct clone survives the original's
  release. Callback write and exclusive permission refinement is transitive.
* If a body preserves its contract given valid summaries for its direct
  recursive calls, the result holds for every finite returning call tree.
* Starting from a consistent cell, every modeled guard transition preserves
  mutual exclusion. A cell with no strong owners cannot acquire another.
  A closed or strictly newer ticket generation rejects the old ticket.

Six further statements connect the rules across abstractions.

* `returned_field` checks a projected view at any depth and its invalidation
  when an origin is retired.
* `specialized_alias` preserves invalidation across two field layouts that
  resolve to the same generation.
* `mutual_rule` specializes call-tree induction to a family of procedures
  with one contract per procedure.
* `payload_lifetime` proves that after the last strong reference and guard
  close, the modeled cell stays unpinned.
* `callback_origins` proves that a live declared source set covers a valid
  view with a subset of those origins.
* `interface_preserves_results` proves by induction over nested result
  products that narrowing loan origins preserves liveness, the list of
  owners and their uniqueness, assuming corresponding owning leaves have
  the same allocation identities.

The compiler uses the [generated access, conflict and callback decisions](../../rust/src/memory_ownership_rules.rs).
Its [control flow analysis](../../rust/src/memory_ownership_flow.rs) checks
back edges and widens changed facts using the existing structural budget.
The [borrow analysis](../../rust/src/memory_borrow.rs) checks each possible
source and invalidates conflicting borrows. An expired borrow matters only
when accessed again. Explicit contracts that exceed the proof limits stop
the build.

## Reproduce the checks

From a built checkout with Lean 4 on PATH, run

```sh
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
python3 -m unittest tests.test_project_ownership_flow tests.test_project_contract_composition
python3 -m unittest tests.test_project_ownership_advanced tests.test_vet_ownership_replay
python3 -m unittest tests.test_contract_tls tests.test_shared_ownership
```

The proof tool checks theorem dependencies and compares the generated
Rust tables and Odin guards with the checked-in files. The
[closed controls](../../proofs/VetChecks.lean) require the kernel to
reduce both positive and negative cases. It also compares Lean with the compiler
on 48 combinations of two possible borrow origins, a third independent
allocation, shared and exclusive access, cleanup and last use. A further
36 cases compare direct and deferred cleanup through aliases on `break`,
`continue` and `return`. Another 32 cases cover moves, alias copies, replacement and independent
clones, and nine compare the callback permission combinations. Another
36 compare projected callback results across three declared origin sets,
three choices of release, two aliases and two result fields. Negative
programs are checked without execution.

The [runtime history test](../../tests/test_shared_ownership.py) independently
predicts the outcome of every five-operation sequence over two reader slots,
one writer and the last strong reference. It also checks weak upgrades after
each operation. All 16,807 sequences run with normal checks, with assertions
disabled, and with the unchecked release flags.

## Trusted boundary

The general ownership rules assume correct source resolution, complete
control flow, conservative origin sets and correct normalization of each
edge. The replay tool checks agreement between two readers of the same
frontend AST. Both readers, the frontend, type resolution, byte hashing,
the correspondence to generated Odin, the backend and the allocator remain
trusted. The proof assumes valid inputs, enabled bounds checks, the
selected startup profile and the documented behavior of library calls.
It does not prove termination, stack capacity, resource availability,
concurrent safety or foreign code.

The ticket proof uses fresh generations and counters derived from active
tickets. The physical pool must validate handles, maintain the counters
and invoke destruction correctly. The generated guards and runtime tests
reduce this boundary. The allocator, slot implementation, concrete
graph copier and emitter are still trusted. The abstract model does not
verify the entire Rust analyzer or every project receiving a safe verdict.

## Worker protocols

[Work with checked workers](../../runtime/workers/README.md) to opt into
the concurrency rules. [VetWorkers.lean](../../proofs/VetWorkers.lean)
checks the following claims about the ownership model.

| Model | Checked property | Assumed facts at the boundary |
| --- | --- | --- |
| Job lists | Compatible submissions and joins preserve pairwise access permissions. Joining one reader leaves the others effective. Projecting a list of field paths agrees with checking the active jobs for each allocation identity. | The source checker identifies the jobs, every alias and each real join. |
| Record leaves | Every transferred root is live and owned. Separate subsets of an exclusive payload cannot share a root. Read-only loans may repeat roots. | Field enumeration is complete and uses the right generic specialization. |
| Shared cells | Guards pin live cells. Readers exclude a writer and expired strong references cannot revive. Replacing a payload preserves the separation of independent copies. | Locks and reference counts follow the modeled transitions. Deep clones use fresh generations. |
| Scoped parallelism | Nonoverlapping half-open ranges have no shared index. Every in-range index belongs to exactly one quotient and remainder partition. In a trace of writes confined to those partitions, the final value at an index depends only on its own lane’s ordered writes. | Bounds are checked and nested jobs finish before a borrow ends. |
| Messages | Delivery needs a send. Cancellation excludes delivery. Every reachable FIFO state respects capacity and unique pending tokens. For arbitrary producer completion orders, a drained queue returns each submitted generation once, in submission order. Close requires an empty queue. | Each producer receives an independent payload, the parent controls the ring and each receive joins the correct worker. |
| Atomics | Fetch returns the old value. Compare-exchange changes the state only on a match. Sequential fetch-add steps accumulate modulo the word size. | The platform linearizes operations in a sequentially consistent order. |

Lean generates [six decision functions](../../rust/src/memory_worker_rules.rs)
for access, callback effects, delivery, cancellation, queue transitions and
interval separation. The compiler uses the generated tables directly.
Run
`python3 tools/check_vet_proof.py` to check the theorems, dependencies
and generated tables. With `--compiler rust/target/release/thor-rust` the
same check replays 132 worker cases in real source. These cover 24 record
submissions, 16 intervals, 60 projections with pending or completed jobs,
16 direct or nested callback effects and 16 parent accesses after partial
or complete joins.
Rejected submissions must diagnose the actual call, so a later cleanup
error cannot make a failed check look successful.

The proof assumes accurate origin sets, callback
effects, join edges and synchronized operations. The native implementation,
extraction of these facts from source, thread scheduling and the host
memory model remain outside the proof. The single-file certificate mode
does not issue worker certificates.
