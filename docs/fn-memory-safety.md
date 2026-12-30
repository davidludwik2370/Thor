# Memory safety of fn

## Contract and boundary

In a normal build Thor checks every executable `fn` specialization for purity,
result ownership and memory safety before runtime or `#run`. It rejects known
errors and operations whose safety it cannot establish within its proof limits.

**The caller must supply valid storage.** Inputs must be initialized and valid
for their declared types. A borrowed slice or string must refer to accessible
storage that stays live throughout the call. For example, given a three-element
slice, a function can check that index two is in bounds. The length still says
three if an ordinary caller has already freed the backing allocation. Within
checked `fn` code, the compiler can prove a narrower requirement for a known
helper. For example, after `delete(xs)`, a helper that only returns `len(xs)`
can safely inspect the header. An opaque callback still requires live storage. The caller
must also prevent concurrent mutation that would invalidate a borrow or race
with the function's accesses. A non-nil callback must implement its declared
`fn` contract.

**Nil is a valid callback argument.** In
`apply :: fn(cb: fn() -> int) -> int { cb() }`, passing nil is legal.
If execution reaches `cb()` with a nil target, the program traps before the
indirect call. A branch that skips the call can complete normally. Thor diagnoses
a statically known nil target at the call site and inserts a guard where the
target might be nil. Known functions and calls dominated by a non-nil check need
no extra guard. The same rules apply to inspected helpers called from a `fn`
and to compile-time execution.

Under these entry conditions, an accepted checked function can safely read its
inputs, manage local storage and return owned results. It must preserve the
lifetime of every reference it uses. Invalid releases, dangling references and
unproved operations are errors. Native checked bounds and compiler-generated
allocation-size and callback guards may terminate execution. Disabling assertions
preserves these guards. The existing restrictions on pure input types still
apply. Pointer contracts also cover inspectable ordinary helpers and local
allocations inside a function.

This is a language and implementation contract. Its trusted components include
the Thor checker and lowering, the Odin backend, reviewed runtime operations
and the allocator. Termination, successful allocation, cleanup of arbitrary
resources in ordinary procedures and program-wide race freedom are separate
properties.

## Machine-checked subset

The [checked function proof](../verification/phase3/function-proof.md)
covers every attempted access in an accepted execution model, including
paths that loop forever or end in a trap. It checks normal returns for
ownership transfer and cleanup. The proof requires a faithful model of
the inputs, operations and choices. Matching every path in the shipped
compiler to that model remains open.

The optional [function certificate](validation/vet-checked-functions.md)
checks a normalized acyclic graph of pure functions over integers, bytes and
slices. It covers concrete generic instances and finite sets of first-order
callbacks. The source reader can reduce a [restricted scalar loop or tail
countdown](validation/vet-checked-functions.md) to the graph
under separate repetition theorems.
For the normalized operations, Lean proves that every accepted path respects
the caller's storage and releases every local owner except a whole returned
result. This includes overlapping inputs, early returns and reverse-order
cleanup. Each helper may borrow its arguments and transfer a fresh result.
The converse holds for graphs satisfying the same obligations within the
certificate budget. The proof assumes accurate extraction and lowering.
An input callback must belong to the target set supplied or established by
`--infer-callbacks`. General recursion, loops that change ownership and unknown
callback targets remain outside this proof. The separate `--check-odin` option
checks a smaller subset against normalized emitted Odin.

## Unchecked builds

Passing `-no-bounds-check` explicitly opts out of bounds safety, including
inside `fn` and its helpers. Odin omits native bounds checks even where the
source uses `#bounds_check`. The caller takes responsibility for dynamic
indices and slice bounds. Strict analysis still checks ownership and releases,
and retains the callback guards. Passing `-disable-assert` alone preserves the
full checked contract.

The historical `--fn-safety=off` and `--fn-safety=prototype` settings can relax
analysis only alongside that explicit unchecked flag. All three modes enforce
`strict` in checked builds. In an explicitly unchecked build, `prototype`
reports proof gaps as information and `off` suppresses the additional lifetime diagnostics.
The named-allocation cleanup rule applies in both modes.
Both preserve the established purity, input-permission and result-ownership
rules. A source-level `#no_bounds_check` access still requires a static bounds proof
in a normal build.

```sh
thor build .                         # checked fn contract
thor build . -disable-assert         # same contract
thor build . -no-bounds-check        # caller takes responsibility for bounds
```

## Owners, aliases and effects

The analysis follows borrowed inputs and allocated owners through aliases,
record fields, slice views, multiple results, generic substitutions and callback
values. Scalar copies do not inherit the backing storage's lifetime. Header-only
queries, such as `len`, do not read the payload. An operand can still have
effects when its header is evaluated. For example, `len` of a fixed-capacity
dynamic array reads its length, while its capacity is a type-level constant.

The checker tracks element references across shallow `copy`. A verified
`pure.clone` gives the copy independent storage. A zero-initialized local
dynamic array of reference-free values can grow repeatedly when the only
uses of its header are native appends and returning it. Taking a view makes
the compiler check whether subsequent growth could invalidate that view.

An unnamed slice or dynamic array returned by a checked `fn` can be consumed
repeatedly by a value loop (`for x in rows()`) or a spread append
(`append(&dst, ..rows()[:])`) when its elements contain no references or
callbacks. The scratch allocator reclaims the temporary storage. A named
owner still needs cleanup or transfer. For a spread from an existing slice,
the source must survive any relocation of the destination.
If a helper grows a named array through a pointer, deleting the updated array
discharges the original cleanup obligation when every returning path installs
the replacement backing. Views taken before the call still need a liveness proof.

A package constant loaded with `#load` has static backing. A function can
read its string or slice, take its length, and copy its contents into an owned
buffer. Writing through an alias or passing it as a helper's copy destination
is rejected. Clone the bytes before modifying them.

```thor
read_copy :: fn() -> int {
    values := make([]int, 1)
    values[0] = 7
    answer := values[0]
    delete(values)
    answer
}

// Rejected: alias still refers to the released backing storage.
// bad :: fn() -> int {
//     values := make([]int, 1)
//     alias := values[:]
//     delete(values)
//     alias[0]
// }
```

A result requiring backing storage must have an owner created in the function or
by a verified operation it calls. Borrowed results require an explicit clone;
proven owned results can be forwarded. This rule also covers nested, named and
multiple results. See the [ownership contract](extension-contracts.md#ownership-of-fn-results).

### Named allocations

A named allocation inside a `fn` needs an explicit cleanup or a transfer to a result on every reachable normal exit. This applies to declarations, assignments, owned helper and callback results, and early returns. The compiler checks this before optimization or `#run` evaluation in debug and release builds.

```odin
label :: fn(n: int) -> string {
    text := f"item {n}"
    return text
}

width :: fn(text: string) -> int { len(text) }

label_width :: fn(n: int) -> int {
    text ~:= f"item {n}"
    return width(text)
}

temporary_width :: fn(n: int) -> int { width(f"item {n}") }
```

In `label` the caller owns the returned string. In `label_width` the scoped declaration releases it on exit. Changing that declaration to `text :=` produces a build error until you add cleanup, such as `defer delete(text)`. In `temporary_width` the compiler releases the anonymous argument after the call.

The obligation follows the allocation. A copy of a string or slice header can release or return the same owner. Rebinding the original name leaves the first allocation outstanding. A deferred delete reads the binding when the defer runs. Borrowed inputs, static strings, and stack arrays need no cleanup. A string in `s :: #run label(7)` is static. With `s := #run label(7)`, each execution creates an owned string and the rule applies. Container deletion and scoped cleanup are shallow, so separately owned elements need their own cleanup or transfer. The compiler and TLS highlight the binding. An origin note points to a distinct allocation site, such as `make` inside a slice expression. An exit note identifies an early return or a more distant exit. A direct allocation followed immediately by the function’s sole return needs only the binding error. [Executable ownership cases](../tests/test_fn_named_owners.py)

For a runtime callback returning `[][]int`, `rows := callback()` names the outer slice. After `delete(rows)`, the function’s scratch allocator reclaims unseen inner rows on exit. Binding `row := rows[0]` makes that row an explicit cleanup or transfer obligation. Returning the outer slice after freeing a row it still references is a build error. [Allocation-tracking and rejection tests](../tests/test_fn_named_owners.py)

Deferred actions and scoped cleanups run in reverse registration order on each
scope exit. A labeled `break` or `continue` runs cleanup in every scope it exits.
The checker validates the lifetime of returned storage after those actions.
Odin snapshots a native return value before running defers. A Thor function
with owned results promotes its result slots after user defers. A deferred write
can replace a named slot, including one whose previous backing was released.
Reading that old backing while evaluating a return expression is still an error.
A shared payload read is valid when the selected local header points to live
storage on every incoming branch. For example, one arm can switch a view to
`b` and free `a`, while the other keeps reading `a`. Copying the selected
header preserves this fact, including when a conditional expression, a switch
expression, or an `or_else` fallback selects it. A later release or possible relocation invalidates
it for the affected backing, including copies already passed as arguments.
Cleanup and ownership transfer still require their own proofs.

When two branches select different named result owners and free the other allocation,
they can share a return. The checker keeps up to two ownership states at a join
when merging them would mix result owners and cleanups. Additional paths can
still require separate returns to verify.
The selected branch of a native `when` registers its defers in the enclosing scope.
An `or_return` in a declaration, assignment or statement can exit with the callee's
status and the current named results before the next statement or assignment runs.
This also applies in `if`, `switch` and loop initializers and loop post statements.
For an `or_return` nested inside a larger expression, an explicit status check
and early return let the checker follow both paths.
The checker evaluates a loop condition again using the storage state at
the end of the previous iteration. A range descriptor is evaluated once, and each item retains its own
owner. References to loop and block locals expire at that scope's end.
A pointer to a container header must preserve both the header and payload owners.
Panic/unreachable paths terminate, but evaluating their arguments still requires
live storage.

A computed callback target is evaluated once before its arguments. If a branch can select a caller-supplied target, an indirect call must satisfy the declared callback contract for every possible target.

Ordinary helper procedures need inspectable bodies or a reviewed contract.
Writes, reads, releases, nullable entries and growth effects propagate to the
caller. A conditional write preserves both possible owners of the destination
cell. Appending through a pointer to a fixed-capacity array preserves the owners
of its existing elements. An ambiguous ordering between aliased writes is rejected.
A pure callback borrows inputs and produces independent owned results according
to its declared contract; its concrete implementations are checked separately.

Formatting validates each field in evaluation order, including effects from
dynamic widths. Default f-string argument cleanup uses the same expression
boundary as lowering, so borrowing a temporary string cannot extend its lifetime.
Ordinary sequence comprehensions retain the source/element owners and repeat
filter/output effects in the bounded loop proof. Spread comprehensions and
allocation generations that exceed that proof remain explicit errors.

### Parallel callbacks

In a checked `fn`, `pmap` checks the selected callback and waits for all jobs to
finish. For a job that writes through a pointer, the compiler must also prove
that the destination is live, writable, and valid at the call. For example,
`basic.pmap([]^int{&a, &b}, set)` can write to two separate local integers.
Writing through a pointer derived from a borrowed slice input remains an error.

When a callback has pointer-entry or mutation obligations, the checker can
inspect up to 64 individual rows of a known-length slice literal, including
through a local binding. It can apply a single job's effects to the caller's
state, including an output-buffer assignment. For multiple writing jobs it
currently recognizes scalar values and pointers to distinct local scalar cells
or constant-index array elements. A worker may also release a scalar slice when
each job owns a distinct allocation. Overlapping or unresolved destinations
require a different implementation. The worker count does not establish
independence. Read-only mappings without per-job obligations do not need
this finite-row proof.

## Finite proofs and generic code

Branch joins, switch/fallthrough edges, heap cells, nested numeric storage and
recursive summaries have bounded representations. Budget exhaustion, unstable
recursive summaries and unresolved types produce errors. Unknown foreign or
library effects, custom allocators, unsupported custom reference layouts, and
unmodeled projected-address operations remain errors. Use supported operations,
make ownership explicit, or use ordinary `proc` code for such cases.

A function can transfer a named allocation by storing it at a runtime index
in a local fixed array and returning the whole array.

```odin
place :: fn(second: bool) -> [2][]int {
    row := make([]int, 3)
    rows: [2][]int
    i := 1 if second else 0
    rows[i] = row
    return rows
}
```

Either choice of slot transfers `row` to the caller. The same rule covers
an inline record field or a nested array element. Overwriting its only
slot with `nil` leaves `row` outstanding. Deleting `row` while its header
is still in the returned array leaves a dangling result. Both are build
errors. Returning only `rows[j]` requires proving the selected element
carries the owner on every path where that owner needs transferring.

The checker tracks inline array copies independently and accounts for writes
through views and helper calls. After `rows[i] = row`, clearing `rows[k]` and then deleting `row` is safe
only if the slot holding `row` was cleared. Two consecutive writes using the
same index binding are one case the checker recognizes. If equality depends
on a relationship between index expressions that the checker cannot prove,
it can still reject a safe return.

An unused generic template has no executable specialization to certify. Every
concrete specialization that native inference emits must match the compiler's
checked proof inventory. Generated compile-time guards reject an unseen instance,
including instances introduced indirectly by native inference. A generic scalar
reader can qualify for all types satisfying native guards
on its field selections, scalar operands and result types. For example, a reader
can access an integer field of a caller-private record. A wrapper that only
forwards its parameter to the verified deep clone can also accept a private
record whose direct field types, offsets, size and alignment match the checked
record. A helper chain that only forwards type identities, computes sizes and
performs scalar arithmetic can use a caller-local type when the compiler
establishes that property in every branch. Other generic bodies require a
checked concrete instantiation whose types can be named in the generated guard.
These guards add no procedure parameters or runtime dispatch.

The analysis cache is local to a resolved source graph and concrete substitutions.
Persistent `#run` requests include the effective safety policy and contract version,
in addition to compiler/source identities. A warm evaluation cache cannot bypass
validation or reuse a relaxed proof for a checked build.

## Executable coverage

| Obligation | Regression coverage |
| --- | --- |
| Default enforcement and unchecked opt-out | [base suite](../tests/test_fn_safety.py), [guarantee boundaries](../tests/test_fn_safety_guarantee.py) |
| Aliases, views, cleanup, callbacks and cache ordering | [base suite](../tests/test_fn_safety.py) |
| Reads after a runtime branch, with two allocations and two aliases | [Rust branch-merge invariant](../rust/src/fnsafety.rs), [exhaustive source cases](../tests/test_fn_safety_branches.py). The source oracle checks 13,010 safe reads (556 depend on which arm selected the alias), 4,340 unsafe reads and the exact outstanding cleanup obligations. It repeats each read directly, through a helper and in a deferred action. The Rust oracle also checks nested joins and releases between reads. Helper, defer and relocation fixtures check the consuming expression. |
| Switches, heap effects and bounded recursion | [flow suite](../tests/test_fn_safety_flow.py) |
| LIFO cleanup and the owner returned on each exit | [Bounded ownership and execution oracles](../tests/test_deferred_exits.py) and [TLS diagnostic ranges, cleanup notes and unsaved repairs](../tests/test_deferred_exits_tls.py) |
| Named allocations released or returned on every normal path | The [concrete-path oracle](../tests/test_fn_owner_transfers.py) compares the exact set of outstanding owners for 256 branch, defer and return combinations, 488 indexed cleanup or return combinations, and 390 whole-array transfers. Another 60 cases check immediate and deferred release against the actual returned slots. It also checks helper out parameters and whole-array callback results. The [build and runtime fixtures](../tests/test_fn_named_owners.py) cover temporary strings, scoped owners, generic calls and `#run`. |
| Managed numbers, relocation, opaque/cyclic results and nullable entries | [contract suite](../tests/test_fn_safety_contracts.py) |
| Repeated conditions, range elements, header pointers, panic arguments and native specialization guards | [guarantee boundaries](../tests/test_fn_safety_guarantee.py) |
| Live diagnostics, source ranges and unsaved recovery | [TLS suite](../tests/test_fn_safety_tls.py) |
| Ownership and compile-time cache conformance | [extension contracts](../tests/test_extension_contracts.py) |

Runtime oracles exercise checked, assertion-disabled and fully unchecked builds
using explicit conditionals/Python verdicts. The unchecked run checks runtime
behavior and retained arithmetic guards; it does not carry the full guarantee.

## Validation on November 29, 2026

The maintained suite selected 5,478 tests on ARM64 macOS. Including the
separate opt-in Finder launch, 5,459 passed and 19 required another
platform, SDK or shell. The Rust compiler, installer and VS Code client passed
their 136, 16 and 206 unit tests respectively.

All 13 benchmark workloads met the 5% target for both cold and warm
builds. The largest paired median increases were 1.44% (hilo_test) cold and
1.60% (cyclic_graphs) warm. For `hilo_test`, the changes were +1.44%
cold and +0.55% warm. For `poker_pmap`, they were
+0.67% cold and +0.19% warm.
These are host-specific measurements from seven alternating pairs against
`86a359a`, with independent project and SDK caches for each compiler.
[Timings, compiler identities and test inventory](benchmarks/fn-safety-mandatory-2026-11-29.json)
