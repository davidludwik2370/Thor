# Safe Rust comparison suite

Run from the repository root with Rust and Odin installed.

```sh
python3 -m unittest tests.test_safe_rust_compatibility tests.test_worker_contracts tests.test_worker_composition tests.test_worker_interactions tests.test_contract_tls
```

[The paired tests](../../tests/test_safe_rust_compatibility.py) compile and execute
each valid Rust and Thor program. They then change one ownership decision,
compile the negative Rust program for metadata only, check its diagnostic code
and require the Thor compiler and vet to reject the corresponding change.
Negative programs never execute. Rust serves as an independent reference for
the chosen patterns. Some examples use different representations or cleanup
mechanisms. A Rust rejection alone cannot establish a Thor memory error.

## Single-threaded comparisons

| Pattern | Valid use | Change that must fail |
| --- | --- | --- |
| Generic record | Read a view into a specialized scalar slice field | Retire that field first |
| Generic rows | Drain independent rows and release the table | Release twice |
| Partial move | Keep reading the other field | Read the field that moved |
| Named returned view | Use a tail while its source lives | Release its origin before the read |
| Named owned result | Release the returned allocation | Release twice |
| Conditional owner | Assign different fresh owners and return after the branches meet | Retire the result on one path |
| Cursor | Advance a borrowed slice | Retire the original collection too soon |
| Callback view | Return a view through a checked callback | Release its source too soon |
| Single-threaded reference count | Hold an independent strong ticket | Reuse a closed ticket |

A bounded experiment assigns two fresh sizes, no value, or deferred release
to each of three branch exits. Exactly eight of the 64 programs have a live
whole owner on every path. The test computes the expectation from the arm
choices without using the compiler's verdict.

## Worker comparisons

The [checked worker API](../../runtime/workers/README.md) implements a
specific subset of the behavior available through Rust's standard library.

| Pattern | Checked Thor form | Outside this comparison |
| --- | --- | --- |
| Thread transfer and shared reads | Recursively inspect initialized records and concrete generic fields. Move each owner once. Read through multiple aliases until each reader finishes. | User-defined thread safety traits and arbitrary references inside collections |
| Scoped writers | Helpers and nested workers can borrow parameters, stack views or disjoint regions. Use `partition` for runtime splits or `write_range` with known endpoints. | Inferring disjointness from arbitrary runtime index arithmetic |
| Strong and weak references | Synchronized handles retain independent references. Weak upgrade can fail. | Custom reference counts and cyclic reclamation |
| Locks | Generic read and write guards pin the cell. Inline values leave by value. `thor:worker_copy` supports independent snapshots of records with slice fields. | General interior mutability, deadlock detection and lock ordering |
| Messages and producers | Send one typed payload, or cancel before sending. A parent can launch multiple producers and recover queued owners in order. | Arbitrary producers accessing a common queue, unbounded streams and cancellation of running callbacks |
| Sequentially consistent integer operations | Atomic load, store, add, fetch operations, exchange and compare-exchange | Relaxed ordering, custom synchronization and general lock-free algorithms |

[Composition tests](../../tests/test_worker_composition.py) compare all 100 pairs
of half-open intervals on three elements with explicit sets of indices.
They check 60 submission and receipt prefixes against a separate list at
capacities one and two. A poker-style scoring workload partitions 169 inline
result records twice and checks the total. It exercises the worker API
independently of the original games and their existing thread code.

[Protocol tests](../../tests/test_worker_contracts.py) independently enumerate
80 combinations of two worker access modes, shared or separate roots, five
join orders and parent read or write access. Other tests cover guards, alias
copies, cleanup, scalar specializations and a simulated inability to start a
thread. The native checks use ordinary control flow so they still validate
results with assertions disabled.

[Interaction tests](../../tests/test_worker_interactions.py) move nested
records through queues and channels, join child jobs on early exits and
combine snapshots with guards and weak references. They also check a
value-only reduction over a local array of records. Its synchronous
partition proof applies across callers. A borrowed argument still needs
each caller checked. An unrelated unresolved callback keeps its warning.

A [native driver](../../tests/worker_schedules/interleave.odin) runs three
queue producers. Each performs an atomic fetch-add followed by a guarded
write. Semaphores select all 90 orders preserving those three pairs.
The driver checks each old value, intermediate state and returned identity
in checked, assertions-disabled and optimized unchecked builds. This
enumerates the order of six complete operations. It does not model the
instructions inside a lock or every scheduling choice of the operating
system.

On a reviewed configuration the valid examples also require a safe verdict
with zero leak findings and no cleanup budget stops. On Windows the standard
package startup profile remains outside this proof. The suite checks that
specific limitation separately. See the [proof boundary](vet-ownership.md#worker-protocols)
for the model assumptions and generated decisions.
