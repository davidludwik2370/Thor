# Ownership checks and their proof boundary

[The Lean model](../../proofs/VetOwnership.lean) describes ownership after
the compiler has resolved names. A storage identity denotes one allocation
generation. A view records a set containing every possible origin. Copying
the view preserves its identity and its history of conflicting accesses.

## What Lean checks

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
python3 -m unittest tests.test_contract_tls tests.test_shared_ownership
```

The proof tool checks theorem dependencies and compares the generated
decision tables byte for byte. It also compares Lean with the compiler
on 48 combinations of two possible borrow origins, a third independent
allocation, shared and exclusive access, cleanup and last use. A further
36 cases compare direct and deferred cleanup through aliases on `break`,
`continue` and `return`. Another 32 cases cover moves, alias copies, replacement and independent
clones, and nine compare the callback permission combinations. Negative
programs are checked without execution.

The [runtime history test](../../tests/test_shared_ownership.py) independently
predicts the outcome of every five-operation sequence over two reader slots,
one writer and the last strong reference. It also checks weak upgrades after
each operation. All 16,807 sequences run with normal checks, with assertions
disabled, and with the unchecked release flags.

The model assumes correct source resolution, complete control flow,
conservative origin sets, and correct normalization of each edge. The
translation to this model, the full Rust checker, the backend, and allocator
behavior remain outside this proof. Library effects assume the reviewed
implementations. The cell model assumes correctly validated tickets,
fresh generations and correct counting. The concrete pool and its allocator
are tested separately, including with assertions and bounds checks off. A successful build or vet verdict does
not issue a Lean certificate for an arbitrary procedure. The separate
[checked function certificates](vet-checked-functions.md) cover their
own smaller source fragment.
