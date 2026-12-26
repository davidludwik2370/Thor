# Ownership checks and their proof boundary

[The Lean model](../../proofs/VetOwnership.lean) describes ownership after
the compiler has resolved names. A storage identity denotes one allocation
generation. A view records a set containing every possible origin. Copying
the view preserves its identity and its history of conflicting accesses.

## Checking one program

Regular builds check explicit contracts on both the procedure and its
callers. A caller can obtain a slice from a checked `fn`, hand it to
a `.take` procedure and release the resulting owner. This uses an
already completed proof of a direct, non-generic function with scalar
or flat numeric slice arguments and one such result. Each slice must be
live at the call. A default parameter or a callback signature requires
separate reasoning. This compiler check works independently of the
offline certificate subset below.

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

The tool takes one private snapshot. Rust exports resolved operations and
Python reconstructs lexical slots from the frontend tree. After checking
the SHA-256 and verdict inputs, the tool embeds the original bytes and
the proposed [program](../../proofs/VetReplay.lean) in the proof.
[ThorSource](../../proofs/ThorSource.lean) reads those bytes without the
frontend. It reconstructs scopes, return slots, cleanup registrations,
control flow, helper frames and result promises. Lean must prove that the
entire operation tree agrees before the proof can apply to this file.
Matching digests or agreement between the first two readers alone cannot
establish that equality.

An evaluator selects claims. Lean's kernel checks each positive claim.
Verification rebuilds the proof and compares text. It never executes the
submitted certificate. Regenerate certificates made with the old format.
**Certificates contain the source**, including unused declarations. Treat
them as you would the original file.

**What a successful ownership certificate establishes.** Given faithful
translation and the runtime assumptions below, the checked program
satisfies all of these properties.

* The startup and coverage inputs justify a safe verdict under the
  [decision rule](../../proofs/VetVerdict.lean).
* Every modeled element access that passes the bounds check is inside
  a live allocation. Slicing stays within the original storage.
* No modeled path can use a retired generation or release a borrowed
  slice. All normal exits leave no outstanding modeled allocations.
* A read-only helper preserves the caller's live allocations. It returns
  a live borrow of its argument or transfers exactly one fresh whole
  owner, as promised. A consuming or transferring helper retires access
  through earlier aliases. The check includes deferred cleanup.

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

For read-only calls, use direct, nonrecursive helpers with one slice argument
and one slice result. They can use `[]$T` for the input and `[]T` for
the result. The supported annotations are
`@(contract={.read(xs), .return_view(xs)})` and
`@(contract={.read(xs), .return_owned})`, with the appropriate argument
name. A named result can be assigned before a bare return. For a generic
helper that returns a view, use the read and return-view contract if plain
vet cannot infer the relationship. A source translation alone never turns
an undetermined project into a certified one.
For a fresh owner, allocate it explicitly and
arrange for the caller to release it.

Two more direct, one-argument contracts are available in this replay.

* `@(contract={.take(xs), .return_owned})` with the body `return xs`
  transfers a whole owner. The caller must use the returned handle and
  release it. Old aliases lose access even if the address is unchanged.
* `@(contract={.consume(xs)})` with a single `delete(xs)` or
  `defer delete(xs)` releases the owner. A caller can defer this call.

Lean checks the helper body as well as the clause. Conditional transfers,
stored owners and general `.owns` relationships remain outside this replay.
A single local `make(map[int]int)` in `main` can also be checked. The map
acts as one logical owner with scalar accesses at literal keys. The proof
does not describe bucket layout, copying handles or keeping borrowed keys.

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

### Checking the emitted code

Add `--check-odin` to the `--ownership` command when issuing and replaying
the certificate. The tool transpiles the original bytes in a temporary
directory. The [adapter](../../tools/odin_certificate.py) recognizes
compiler-generated wrappers and normalizes private names.
[OdinReplay](../../proofs/OdinReplay.lean) reads the normalized output,
checks allocator captures and cleanup order, and compares the lowered
call structure. A move still has to call the forwarding body. Its
physical header copy must also pass access and cleanup checks. An
unrecognized output shape stops certification.

This verifies the modeled ownership operations for that translation.
It assumes the adapter and the semantics of runtime primitives.
Arbitrary Odin code, native code generation and the allocator remain
outside the proof.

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

The proof tool checks that every Lean module under `proofs/` is in the
inventory. It asks Lean for the transitive assumptions of every kernel
declaration in those modules, including private helpers and definitions.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. An additional
list of required theorem names catches accidental deletions. Lean's
compiler-generated unsafe code is outside this dependency check.

The tool compares generated Rust tables and Odin guards with the checked-in files. The
[closed controls](../../proofs/VetChecks.lean) require the kernel to
reduce both positive and negative cases. It also compares Lean with the compiler
on 48 combinations of two possible borrow origins, a third independent
allocation, shared and exclusive access, cleanup and last use. A further
36 cases compare direct and deferred cleanup through aliases on `break`,
`continue` and `return`. Another 32 cases cover moves, alias copies, replacement and independent
clones, and nine compare the callback permission combinations. Another
36 compare projected callback results across three declared origin sets,
three choices of release, two aliases and two result fields. Negative
programs are checked without execution. A rejection must report a contract
error at the expected operation. The checker inspects the primary JSON
diagnostic, so a matching source excerpt or secondary note is insufficient.

The [runtime history test](../../tests/test_shared_ownership.py) independently
predicts the outcome of every five-operation sequence over two reader slots,
one writer and the last strong reference. It also checks weak upgrades after
each operation. All 16,807 sequences run with normal checks, with assertions
disabled, and with the unchecked release flags.

## When a warning can be removed

[VetVerdict](../../proofs/VetVerdict.lean) generates the decisions used by
[the evidence tracker](../../rust/src/memory_evidence.rs). The model assumes
the compiler supplies all relevant sites and observations from one complete
proof. It distinguishes four obligations.

| Finding | Required evidence |
| --- | --- |
| Lifetime | Cover every contributing site. A complete project proof may also establish that the exact partition operation is independent of its callers. |
| Possible leak | Cover every site and establish cleanup for the corresponding owner. An empty observation history gives no credit. |
| Parallel callback result | Cover all sites and prove the callback obligation in the project proof. |
| Analysis budget stop | Cover all listed roots and complete the independent cleanup audit. |

For any finite history, `observation_exact` and `outstanding_sticks` show that
an earlier outstanding owner cannot be erased by a later successful release.
For example, when the same allocation runs on two paths, cleanup on the
second path cannot excuse missed cleanup on the first. A replacement proof
may fill missing observations only if it preserves every recorded result.

Local checks in the compiler and TLS cannot close callback or budget
obligations. Their owner evidence also requires a completed check without
untracked owners. The project verdict is computed before applying this
filter. Definite findings never enter the filter. The model does not
prove that the compiler found every path, correctly associated observations
with source operations, or displayed the right diagnostic. Regression tests
exercise those boundaries separately.

## Trusted boundary

For a file in the admitted grammar, `ThorSource.Checked` ties the
guarantee to a successful translation of those exact bytes.
`unique_translation` rules out two different successful results for the
same file. `no_certificate_on_gap` excludes a claim when translation fails.
The grammar describes a small subset of already type-checked Thor. Its
correspondence to the full Thor language and generated Odin is still a
modeling assumption. File selection, hashing, static types, startup and
coverage facts, backend and allocator remain trusted. Inputs must be
valid, bounds checks enabled and library contracts accurate.

Outside the source subset, the general ownership theorems assume complete
flow and conservative origin sets on normalized operations. They do not
prove termination, stack capacity, resource availability, concurrency
safety or foreign code.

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
| Job lists | A single ticket can lend several fields. Accepted launches and waits preserve pairwise access permissions. Waiting through any copy closes that ticket's loans and leaves other jobs effective. Future fresh launches cannot reactivate the old ticket. | The source checker supplies complete field identities, fresh tickets, their aliases and each real join. |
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
same check replays 164 worker cases in real source. These cover 24 record
submissions, 16 intervals, 60 projections with pending or completed jobs,
16 direct or nested callback effects, 16 parent accesses after partial
or complete joins and 32 copied-ticket cases with an intervening launch.
Rejected submissions must diagnose the expected expression and reason.
For a worker record, Lean distinguishes expired storage, transferring a
view, repeated roots and conflicting permissions. For example, waiting for
another job can resolve a conflict, but cannot restore a released owner.
`conflict_requires_live` proves that a modeled conflict requires live
fields, suitable ownership and no forbidden repetition. The compiler
comparisons check that the primary message and highlighted argument
match the modeled cause. A separate TLS regression checks the link to the
earlier release, including unsaved edits. These tests do not prove the
wording or ordering of diagnostics for arbitrary programs with multiple
independent errors.

The proof assumes accurate origin sets, callback
effects, join edges and synchronized operations. The native implementation,
extraction of these facts from source, thread scheduling and the host
memory model remain outside the proof. The single-file certificate mode
does not issue worker certificates.
