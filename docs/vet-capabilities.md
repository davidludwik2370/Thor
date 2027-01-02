# What can Thor vet verify?

Use this guide for a checked, single-threaded executable with one `main`.
The [regression tests](../tests/test_vet_capabilities.py) vet the programs
on this page. The **minimum** is that each one keeps its safe verdict
without lifetime, leak or incomplete-cleanup findings. The tests also check
that a known invalid access gets a trace and that missing cleanup gets its
own finding. A more capable checker is allowed to prove additional cases.

`safe` covers memory accesses and releases on paths from startup through
exit in the selected build. A checked trap can stop a path. A program can
still panic, compute the wrong answer, or leak. Check other configurations
separately. [Checked fn](fn-memory-safety.md) has a different boundary.
It relies on the caller supplying valid inputs. Vet checks the caller too.

## What to expect

| When the code does this | Evidence vet can use | Where the proof often stops |
| --- | --- | --- |
| Updates plain values, records and arrays in loops | A representative iteration preserves the same live storage. [Fixed storage tests](../tests/test_project_fixed_storage.py) | An operation changes which allocation a field or index refers to. Some byte buffers need a separate text or initialization proof. |
| Reads a view during cleanup | Vet runs registered actions in reverse order at each scope exit. A deferred read sees the final value of the binding visible when it was registered. A saved view still refers to its original storage. [Deferred read tests](../tests/test_project_deferred_reads.py) | An unresolved callback, labeled branch or unsupported control flow can leave the order or target unclear. |
| Shadows a local or swaps views and callbacks | Vet restores the outer variable when the inner scope ends. Simultaneous stores take their inputs from the old state. Subviews can alias the same slot, while copied callback tables have independent slots. [Scope and assignment tests](../tests/test_project_scope_swaps.py) | A hidden named result, repeated destination, effectful operand or unknown index can require more information. Use distinct destinations and evaluate computed inputs separately. |
| Clones a slice or copies a range | A clone has its own outer storage. A copied pointer or slice still refers to the original child. Vet tracks header replacement, offsets and overlapping copies. [Allocator and copy tests](../tests/test_vet_allocator_copies.py) | A custom allocator needs its own contract. Use the current allocator or a known live arena. Keep each shared child live through the last read, even if you drop the original outer slice. |
| Combines a checked bounds trap with another read | An earlier guaranteed trap ends the path. Vet can distinguish simple indexed operands in assignments on a reviewed backend. | If the evaluation order is unclear, bind the operands in separate statements. A memory-safe verdict still allows a bounds trap. |
| Passes a slice to a helper | The caller owns the backing storage. A `proc` can return a view of an input. [View tests](../tests/test_project_returned_views.py) | A deferred operation, helper or later iteration could invalidate the view. An unresolved specialization or a slice of references needs more evidence. |
| Returns allocated results from a checked `fn` | Vet checks the specialization and actual inputs. In `left, n, right := split(xs)`, it can track two independent flat slice owners and an inline value. [Entry tests](../tests/test_project_memory_verdict.py) and [forwarding tests](../tests/test_compose_coverage.py) | A generic specialization, nested result or input lifetime cannot be matched. A `fn` cannot return a borrowed input slice. |
| Stores rows or keys in a container | Vet distinguishes the table, its slots and separately owned payloads. [Map tests](../tests/test_project_map_ownership.py) and [set tests](../tests/test_vet_set_ownership.py) | A retained address may move, or it is unclear who owns a row after replacement or failed insertion. A shallow copy of a set still borrows its keys. |
| Walks linked structures or calls through a table | Vet can track distinct nodes, cycles, saved aliases and known callback targets. [Graph tests](../tests/test_project_cyclic_nodes.py) and [callback tests](../tests/test_project_callback_tables.py) | An unknown target, unbounded changes to links or a recursive call with different storage needs a stronger argument. |
| Formats text, reads a file or uses an arena | Reviewed operations specify what they retain, return or invalidate. [Library tests](../tests/test_vet_more_contracts.py) | A borrowed string outlives its bytes, an arena can reset, or a call or allocator lacks a contract. A reviewed import alone does not cover every call. |

These are supported patterns. Combining two verified fragments can change
the lifetime of a borrow, the available proof or the amount of work required.
The [full reference](lifetime-vet.md#checked-project-verdict) covers more
specialized operations and the limits on joined workers.

### Which guarantees have a proof?

The guide distinguishes machine-checked rules, individual certificates and
tested examples.

* **A machine-checked rule for ordinary buffers.** For a view of a known
  allocation, vet decides whether an access, subview or release can proceed.
  [The Lean model](../proofs/VetAccess.lean) proves properties of this rule
  and generates [the table vet uses](../rust/src/memory_access.rs).
* **A machine-checked verdict rule.** Given the startup, feasibility and
  coverage evidence, [Lean](../proofs/VetVerdict.lean) decides the result.
  A search limit leaves the project open unless an independent proof covers
  the whole entry point or a feasible violation is established. Rust uses
  [the generated tables](../rust/src/memory_decision.rs). Constructing that
  evidence is still the analyzer's responsibility.
* **Per-program proofs for a restricted source subset.** The optional
  [source checker](#checking-a-source-file) builds a model from an actual
  Thor syntax tree. Lean checks access safety and normal-exit cleanup
  separately for the translated program. The stricter
  [ownership replay](validation/vet-ownership.md#checking-one-program)
  requires both, checks borrowed and owned helper results after cleanup,
  and binds the proof to a safe verdict.
* **A checked call graph over valid inputs.** In the restricted scalar and
  slice fragment, a [function certificate](validation/vet-checked-functions.md)
  establishes access safety, borrowing and normal-exit ownership together.
  It checks concrete generic specializations, direct calls and all supplied
  callback alternatives, including forwarding through helpers. For a
  closed set of direct calls in one file, `--infer-callbacks` also checks
  the target set at each argument position against the source. Lean proves
  both directions of the acceptance rule within this model.
* **Selected generated code.** With `--check-odin`, the certificate also
  checks [ownership operations](validation/vet-ownership.md#checking-the-emitted-code)
  or a [slice-returning function](validation/vet-checked-functions.md#checking-the-emitted-code)
  against normalized output from the transpiler. This step relies on a
  small adapter for compiler boilerplate and on the runtime primitives.
* **An executable minimum for source programs.** The tests require the
  examples below and their specified variations to verify. Separate tests
  check which changes require a trace or must keep the verdict open.
  A compiler regression can break this contract even if the Lean proof
  still passes.

#### What the proof assumes

One identity denotes one allocation generation. Copies and subviews retain
that identity. Every starting view fits its allocation. The caller supplies
the right lengths, normalized offsets, live identities and bounds checks.
For release, the model covers nonempty ordinary heap buffers. Local arrays,
arenas, custom allocators and zero-sized buffers have separate rules.

| Operation | Validity condition | If invalid | If valid but already released |
| --- | --- | --- | --- |
| Read or write an element | `0 ≤ i < len` | A checked bounds trap ends this path | Unsafe access |
| Take a subview | `0 ≤ lo ≤ hi ≤ len` | A checked bounds trap ends this path | Unverified backing storage |
| Release storage | Start is zero and length equals the allocation extent | A live partial view requires another proof | A repeated release is unsafe, even for a partial view |

Lean proves that successful accesses stay in the live allocation, slicing
preserves extent containment and identity, and a successful whole release
retires all aliases without changing any other allocation. For **any finite
tree** of these normalized operations, `exact_on_trees` proves that the model
accepts exactly the trees satisfying the stated safety predicate. Both arms
of a fork must pass. A reachable gap fails certification. A terminal bounds
trap needs no proof of the continuation.

The second theorem, `exact_on_plans`, starts one step earlier. Its small
language includes named slots, shallow header copies, nested slices, element
uses, releases and forks. With initially well-formed views it proves that
lowering any such plan preserves the safety predicate, including absolute
bounds in the original allocation. Slot numbers and offsets are natural
numbers. Allocation, arithmetic, calls and loops must already be resolved.

This model assumes the tree includes every possible execution. It does
not prove how the compiler constructs views, classifies types, resolves
calls, models the SDK or finds all paths. The Rust checker uses the generated
operation table. The source tests cover all twelve decisions on both `int`
and `u8`, including out-of-bounds cases, and exercise independent allocations
through nested slices. The access theorem alone says nothing about cleanup
on normal exit. A live allocation with no further accesses can still leak.

#### Checking a source file

The [source checker](../tools/check_vet_source.py) is a developer tool for
small, self-contained examples. It takes one snapshot, reads the syntax
tree from `thor ast`, runs the release compiler's normal vet checks and
builds a separate [Lean program](../proofs/VetSource.lean). The optional
Rust exporter uses resolved bindings. The replay tool reconstructs lexical
slots separately. Lean then [reads the original bytes](../proofs/ThorSource.lean)
and checks that they translate to exactly the program being certified.
For example,
save this as `main.thor`.

<!-- contract: stable-loop -->
```thor
package main
tail :: proc(x: []int) -> (out: []int) {
    out = x[1:]
    return
}
main :: proc() {
    a ~:= make([]int, 100001) or_panic
    for i in 0..<100000 {
        b := tail(a)
        _ = b[i]
    }
}
```

From a built Thor checkout with Lean available, run

```sh
python3 tools/check_vet_source.py main.thor --require-clean --certificate Replay.lean
```

The command requires both a safe vet verdict and a Lean access proof.
`--require-clean` also requires a separate proof that every modeled
allocation has been released on every normal exit. Without this option, a
missing delete can pass the access check while the cleanup check fails.
The optional certificate contains the **whole source file** as bytes,
its SHA-256, the translated program and kernel-checkable proofs.
Choose a new output filename and share it only where you would share
the original source.
To compare it with a fresh extraction and proof, run

```sh
python3 tools/check_vet_source.py main.thor --require-clean --verify Replay.lean
```

To check a **trusted, locally generated** proof on its own, use the
same temporary Lean environment as the source checker. Use `--verify`
above for certificates supplied by others.

```sh
python3 - <<'PY'
from pathlib import Path
from tools import check_vet_source as proof
with proof.kernel(proof.OWNERSHIP) as (lean, _):
    lean(str(Path("Replay.lean").resolve()))
PY
```

| What the model accepts | What it checks |
| --- | --- |
| Nonempty `make([]int, n) or_panic` and `[]u8` buffers, copies, literal subviews, scalar reads and stores | Each successful allocation has a fresh identity. Freeing a whole view retires that identity for every alias. A new allocation of the same length cannot revive it. |
| Braced `if` and integer `switch`, early and named returns, `defer delete(name)`, `~:=` and `~:>` | A comparison can select either arm. A missing default can fall through. A return skips later statements. Registered cleanups run in reverse order on normal scope exit and read the final binding, including an explicitly assigned return value. |
| Direct, nonrecursive `proc` calls with one slice argument and one slice result | A matching projection reuses the caller's backing storage. A matching allocation transfers a new whole owner. Lean proves that replacing these calls with their summaries preserves the caller's obligations. Other supported helpers get a separate frame and share the heap. Their result must still be live after cleanup. |
| `for i in 0..<n` with a decimal literal or `len(buffer)` as the upper bound | The body must restore the same heap and visible headers on each continuing iteration. Local bindings may go out of scope. Scalar elements may change. The proof covers every finite trip count and checks early returns separately. |

The checker analyzes the example's body once for ten iterations or
100,000. It considers even a zero-iteration path and arbitrary
indices. Consequently, a safe loop that always frees an owner on its
single iteration can fail this proof. Failure to certify gives no unsafe
witness. Consult the regular vet verdict and trace separately.

The current adapter accepts ASCII, one `package main` file, ordinary
identifier names, decimal bounds and a small statement grammar. It rejects
comments, directives, imports, shadowing and unsupported operations in
translated bodies. It allows up to 1,024 AST nodes, five binary choices
and 16 expanded calls. These are limits on the separate replay tool.
Ordinary vet keeps its own budgets and has no Lean dependency.

A certificate applies to the file as read by the restricted Lean grammar.
It assumes correct types, enabled bounds checks, and a backend and
allocator that implement the modeled operations. Ordinary vet remains
a separate analysis. The [source tests](../tests/test_vet_source_proof.py)
compare results on representative programs. The [validation record](validation/vet-source-floor.md)
lists the theorems, controls and measurements.

## Procedure contracts

Vet normally infers how a helper treats each argument. It checks the
helper once and matches the effects to the actual storage at each call.
For example, an allocation returned by a factory is fresh on each call.
Two names for one buffer still designate one owner. A summary that releases
one argument cannot be reused if another argument aliases that storage.

An explicit contract can express a relationship vet needs before it can
finish checking a recursive call.

<!-- contract: recursive-view -->
```thor
package main
@(contract={.read(xs), .return_view(xs)})
suffix :: proc(xs: []int) -> []int {
    if len(xs) < 2 { return xs }
    return suffix(xs[1:])
}
main :: proc() {
    data := make([]int, 200)
    last := suffix(data)
    _ = last[0]
    delete(data)
}
```

If the base case returns, the result refers to `xs`. The recursive call
takes a narrower view of the same allocation. Applying the same rule to
that call keeps the original owner. No copy or runtime check is added.
This argument covers returning calls. It does not establish termination
or rule out a checked bounds trap.

### Writing a contract

Use `@(contract={...})` on a package-level procedure or callback type.
A callback type sets requirements checked against every concrete target.
Give each slice parameter one permission and omit scalar parameters. The
names in the set refer to formal parameters. For example,
`@(contract={.read(src), .write(dst)})` allows a helper to copy elements
from `src` into `dst`. To migrate an old string annotation, replace
`@(vet_contract="read(xs), return_view(xs)")` with the set in the example above.
The compiler rejects the old spelling with a migration diagnostic.

| Clause | Required effect on every normal return |
| --- | --- |
| `.read(xs)` | May read through this input. No writes, drain or release through it. |
| `.write(xs)` | May read or change elements. Keep the storage live. |
| `.exclusive(xs)` | May read or change a flat slice. Keep it live and require exclusive access at the call. |
| `.consume(xs)` | Release the whole allocation once. Release owned rows before releasing their table. |
| `.take(xs)` | Take a whole input. Release it, forward it as an owned result or store it in the specified destination. |
| `.owns(dst, xs)` | Store that input in the caller’s empty slot or append it to the caller’s list. Requires a matching `.take(xs)`. |
| `.drain(rows)` | Release every independently owned row once. The caller still owns the outer slice. |
| `.return_view(xs, ...)` | Borrow from one or more live `.read`, `.write` or `.exclusive` inputs. |
| `.return_owned` | Return a fresh whole allocation or a whole `.take` input. The caller must clean it up or transfer ownership. |

A slice result requires exactly one result clause. For example,
`@(contract={.read(src), .return_owned})` can describe a copy. A caller can
bind that result with `~:=`, delete it explicitly, pass it to a consuming
procedure, or return ownership. Keep the source of a view alive through its
last use. Deleting a view, passing a subslice as a whole owner, or scheduling
a second release with `defer` is an error. Releasing or draining an argument
requires that no other argument in the same call aliases that allocation.
Ordinary `.read` and `.write` arguments can overlap. Neither `.write` nor
`#mut` implies exclusivity.

### Views and exclusive access

Name every possible source of a view once, in any order. Here the selection
depends on the caller. The checker keeps both allocations live through the
last use of `part`.

<!-- contract: view-sources -->
```thor
package main

@(contract={.read(a), .read(b), .return_view(a, b)})
choose :: proc(a, b: []int, left: bool) -> []int {
    if left { return a }
    return b
}

@(contract={.exclusive(xs)})
increment :: proc(xs: []int) { xs[0] += 1 }

main :: proc() {
    a ~:= make([]int, 2)
    b ~:= make([]int, 3)
    part := choose(a, b, len(a) > len(b))
    _ = part[0]
    increment(b)
}
```

Moving the read of `part[0]` below `increment(b)` creates a conflict.
The checker follows copies and subslices of `part`. If the simple selector
above receives a known Boolean such as `true`, only the selected argument
supplies the result. For more complex selectors it keeps the union of
possible sources. The permission on each source describes access inside
the procedure. A returned view borrows its storage, even if the procedure
returned an entire slice header.

Use `.exclusive(xs)` for a flat slice requiring exclusive access. Other
arguments to that call may not refer to the same allocation, even through
a different parameter name. The checker treats different ranges of one
allocation as potentially overlapping. Finish using earlier views before
the call. If the procedure returns a view of the exclusive input, use that
result and its derived views before going back to the owner. A caller may
access the owner immediately after the last use of the borrow. Similarly,
read a view of a dynamic array before appending to the array and obtain a
new view afterward. An append can relocate the storage.

### Loops, returns and cleanup

The checker compares the ownership state at loop entry with every path
that starts another iteration. It checks zero iterations where possible,
applies the post statement on `continue`, and runs deferred cleanup for
each scope left by `break`, `continue` or `return`. A deferred cleanup
uses the binding at scope exit. Keep a separate name for the previous owner
if you replace a binding before releasing it.

For a named slice result, both an explicit return and a bare return save
the outgoing slice header before deferred statements run. Reassigning
the result in a deferred statement cannot redirect that saved view.
Releasing its backing storage can still invalidate it.

<!-- contract: loop-ownership -->
```thor
package main

@(contract={.read(xs)})
scan :: proc(xs: []int) -> int {
    total := 0
    for x in xs {
        temp ~:= make([]int, 1)
        if x < 0 { return -1 }
        if x == 0 { continue }
        if x > 100 { break }
        temp[0] = x
        total += temp[0]
    }
    return total
}

main :: proc() {
    data ~:= make([]int, 100000)
    _ = scan(data)
}
```

An iteration may replace a local owner if the previous generation was
released or transferred and no stale binding is carried into the next pass.
For conditional transfers, finish handling success and failure before
continuing. A list can gain owned rows on each pass if every exit drains
them before list cleanup. A changed list or borrow state may require checking
the body again. This depends on changes to the ownership state, independent
of the trip count. If the proof fails, keep scratch owners local to the loop,
move cleanup before an early exit, or split the operation into helpers.

### Transferring ownership

Use `.consume(data)` when the procedure releases the allocation. Use
`.take(data)` when the caller gives up ownership and the procedure can
also pass it on. For example, `@(contract={.take(data), .return_owned})`
allows `return data` without a copy. After the call, use the returned owner.
The original argument and its aliases are retired.

Add `if ok` or `if !failed` to `.take`, `.owns` or `.consume` when ownership
depends on the procedure’s **single named Boolean result**. The result must
identify the transfer on every normal exit. On the opposite outcome the
caller keeps the allocation. Give both halves of a `.take` and `.owns` pair
the same guard, or leave both unguarded for an unconditional transfer.

<!-- contract: conditional-transfer -->
```thor
package main
@(contract={
    .take(data) if ok,
    .owns(list, data) if ok,
})
push :: proc(list: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(list, data) == 1
}

main :: proc() {
    list: [dynamic][]int
    defer delete(list)
    row :> make([]int, 3)
    if !push(&list, row) { delete(row) }
    for item in list { delete(item) }
}
```

One appended element means the list now owns the row. Zero means `row`
still belongs to the caller. The loop releases every accepted row and the
defer releases the outer list. An unconditional `defer delete(row)` would
release the same storage twice on success. Checking the append count also
works with a full fixed-capacity list such as `[dynamic; 4][]int`.

The checker accepts a direct test, a local copy or negation of the result,
and a helper that forwards the result. An unrelated flag, an ignored result
with pending cleanup, or the allocator error alone cannot prove insertion.
A transfer needs the whole owner, even when a view spans the entire input.
A single-slot destination uses `dst: ^[]int` and `dst^ = data`. Pass the
address of an empty slot such as `saved: []int`, then use and release
`saved` only on success. The destination is implicitly writable. An explicit
`.write(dst)` is optional. Each input may name only one destination.

**Enforcement.** Regular check, build and run commands verify annotated bodies
in the selected Thor sources, even uncalled ones. They follow calls through
constant procedure aliases and through wrappers that carry ownership. The
same checks apply in release builds, with assertions disabled, and during
vet. Contradictory effects and missing proof are both errors. The latter
means the checker needs a simpler expression of the contract. Removing the
annotation restores ordinary inference. It removes this build requirement
and may leave vet unable to prove the project safe.

**Composing contracts.** Use dotted paths for record fields such as
`.consume(p.history)`. For multiple results, name each slice result first,
as in `.return_view(part, xs)` and `.return_owned(saved)`. Declare a callback
type with the same attribute and pass a known implementation. The
[composition guide](ownership-composition.md) gives executable examples and
covers the standard slice interfaces and opt-in `thor:shared` library.

**Checked concurrency.** The [worker package](../runtime/workers/README.md)
extends the single-threaded rules with scoped readers and writers, ownership
handoffs, locked cells and atomic counters. Use checked ranges or runtime partitions for
independent writers. Join every job, receive queued owners in order and
release snapshots independently of their guards. The [compatibility pairs](validation/safe-rust-compatibility.md)
check positive and negative examples in both languages. They sample Rust
patterns and do not establish equivalence with all safe Rust programs.

**Current limits.** Use positional or named arguments, flat numeric or
Boolean slices (including `[]$T` with a supported specialization), tables
of independently owned rows and explicitly initialized plain records.
The checker handles scalar loops, nested conditionals, early exits, scoped
and deferred cleanup, and full table initialization and drain loops.
Direct or mutual recursion with scalar or void results can use declared
permissions. For recursive views use a base return and a direct read-only
tail call that preserves the promised owner. A record result can mix owned
and borrowed fields. Generic record fields can use positional type arguments.
Explicitly typed local callbacks must satisfy the interface on every assignment.
Unknown targets, arbitrary generic element ownership, global escapes, complex
predicates or changing alias graphs can still prevent a proof.
The supported transfer sources are flat slices. Destinations are pointers to
slice slots or to dynamic or fixed-capacity lists of such slices. The checker
inspects the surrounding caller too. If its control flow is too complex,
isolate the allocation, call and cleanup in a small helper with a scalar
interface.

The attribute is erased before Odin compilation. It changes neither runtime
behavior nor `fn` ownership rules. The contract checks slice ownership.
Bounds, thread behavior and whole-program safety still need separate checks.
See [the ownership model](validation/vet-ownership.md) for the formal guarantees
and how to reproduce the comparison with the compiler.

### Other inferred patterns

* **Rows.** Fill every slot of a new slice of slices with a fresh allocation
  using `for i in 0..<len(rows) { rows[i] = fresh() }`. A complete pass over
  the rows may use their elements or release them. Keep outer cleanup
  separate. Skipped slots, shared payloads and early exits need another proof.
* **Linked records.** An integer reduction with a nil base case can reuse
  results for shared children during one read-only traversal. A new call
  checks the links and lifetimes again. A back edge into the active traversal
  needs a separate stopping argument.
* **Conditional release.** Vet can remember one pending release condition per
  allocation. Reuse the same unchanged Boolean or its negation to select the
  surviving owner. Recomputing a condition from mutable data loses that link.

These [compiler regression cases](../tests/test_project_modular_ownership.py)
extend the tested minimum. The new inference rules and induction check have
no separate Lean proof.

## When the verdict is undetermined

Run `thor vet --unverified` with the same target, flags and source. Start
with the first operation you can explain in the call chain. Read the other
reasons at that location too. One check follows concrete paths and another
can reason about all iterations together. They can stop at different places.

1. **Check validity first.** Identify the owner, all copied headers, and the
   last read. Look for a release, resize, replacement or reset in between.
   If the verdict is `unsafe`, follow the trace to the invalid use.
2. **If the data stays live, make that relationship visible.** The examples
   below show equivalent ways to express an existing borrow. Keep guards
   and error handling in place.
3. **If the reason is a budget, check which paths must continue.** Handle
   allocation failure where the program really should stop or recover.
   If no equivalent rewrite helps, keep the correct code and reduce it to
   a small example for a checker improvement.
4. **Rerun vet on the whole entry package.** A smaller program can explain
   a gap. Its verdict covers only that program. Suppressing a notice with
   `vet_ignore` cannot establish a proof.

### Reading a contract diagnostic

Try the [recursive view](#procedure-contracts) without its attribute. Run
`thor vet --unverified`. The first highlighted operation is the recursive
call. Its input is a view of the parameter. Vet needs to know whether the
result still borrows from it. The help uses the names from the declaration.

```text
If 'suffix' only reads 'xs' and always returns a view of it, put
@(contract={.read(xs), .return_view(xs)}) above its declaration.
Keep the owner alive through the last use of the result.
    return suffix(xs[1:])
           ^^^^^^^^^^^^^^
```

Check the base case first. It returns `xs`. The recursive step passes
`xs[1:]`, which has the same owner. Add the suggested attribute and check
again. If any path returns new storage, the suggestion no longer describes
the procedure. A helper with a single consistent result policy, such as
always returning a view or always returning an owned copy, is easier for
both the caller and the checker to use.

| What is highlighted | What to check |
| --- | --- |
| `.read(xs)` and a write in the body | If mutation is required, use `.write(xs)` and ensure callers can provide writable storage. Otherwise remove the write. |
| `.return_owned` on a borrowing body | Return a real owner, or use `.return_view(xs)` and keep the source alive. A view may have several possible sources. |
| A view use and an earlier release or transfer | Finish that use first. If an independent lifetime is required, explicitly copy the data while it is live and arrange cleanup for the copy. |
| The allocation passed to an insertion helper | Check which result means one row was inserted. Match the two guards in the [transfer example](#transferring-ownership) and trace cleanup on both paths. |
| A call through a callback parameter | When the callback only reads a slice, use a named type such as `Reader :: proc(v: []int)` with `@(contract={.read(v)})` above it. Use `Reader` for the parameter type. The compiler checks each concrete target. |
| A release in a partition callback | The job borrows its chunk. Move cleanup of the whole owner to the caller after the partition returns. |

The suggested annotation is a question about intent. Vet offers a concrete
form only for recognized relationships. It never inserts one with
`--apply`. A missing suggestion can mean the call target, alias set, access
order or cleanup is still unclear. An annotation cannot expand the search
limits, justify an unsupported foreign effect or prove arbitrary code safe.

### A record borrows a slice

<!-- contract: record -->
```thor
package main
Box :: struct { items: []int }
main :: proc() {
    xs ~:= make([]int, 3)
    box := Box{items=xs}
    _ = len(box.items)
}
```

The record copies the header. Only `xs` needs cleanup. Here `Box{xs}` has
the same meaning. Positional initialization follows declaration order.
A copy of `box` has its own fields and still borrows the same allocation.

### A helper returns a view

<!-- contract: view -->
```thor
package main
tail :: proc(xs: []u8) -> []u8 { return xs[1:] }
main :: proc() {
    xs ~:= make([]u8, 3)
    if len(xs) < 2 { return }
    view := tail(xs)
    _ = view[0]
}
```

For just this read, `_ = xs[1]` also verifies. When the view itself is
needed, this helper states its source without copying. The equivalent
inline `view := xs[1:]` and temporary `xs[1:][0]` work with `int`, `rune`,
`u8`, `bool` and `f64` in this example. Knowing an element contains no
references can be enough for a read, even when its value is unknown.

### A generic helper uses a specific element type

<!-- contract: generic -->
```thor
package main
Byte :: u8
first :: fn(xs: []$T) -> T { return xs[0] }
main :: proc() {
    bytes ~:= make([]Byte, 3)
    if len(bytes) > 0 { _ = first(bytes) }
}
```

Vet checks the argument's storage at the call site and uses the resolved
element type. The same read works in a `proc`. A second call needs its own
argument proof. A reference-containing type requires more than the scalar
rule, even if another specialization of `first` was verified.

### A pointer to one scalar

<!-- contract: scalar -->
```thor
package main
main :: proc() {
    p := new(int) or_panic
    defer free(p)
    q := p
    q^ = 7
    _ = p^
}
```

Both names designate one cell. Freeing either ends both borrows. With a
nullable result, check `p != nil` before dereferencing it. Use `or_panic`
only when allocation failure really should terminate the program.

### A dynamic array grows

<!-- contract: growth -->
```thor
package main
tail :: proc(xs: []int) -> []int { return xs[1:] }
main :: proc() {
    xs: [dynamic]int
    defer delete(xs)
    append(&xs, 1)
    append(&xs, 2)
    if len(xs) < 2 { return }
    view := tail(xs[:])
    saved := view[0]
    append(&xs, 3)
    _ = saved
}
```

This saves the old integer. Keeping the view and reading it after
`append` can access relocated storage. If the new contents are needed,
take a new view **after** the append and check its bounds again.

### A map may move its entries

<!-- contract: table -->
```thor
package main
main :: proc() {
    table := make(map[int][]int)
    defer delete(table)
    row ~:= make([]int, 2)
    table[7] = row
    table[9] = row
    value, ok := table[7]
    if ok { _ = len(value) }
}
```

Obtain the current entry after insertion. Retaining `&table[7]` across
insertion of another key can leave a stale address. To retain the old row
instead, copy its header before mutation and keep the row owner live.
Deleting the table does not free the row. Here the independent owner
also covers insertion failure.

### Many independent allocations

<!-- contract: allocations -->
```thor
package main
main :: proc() {
    for i in 0..<12 {
        xs ~:= make([]int, 2)
        if len(xs) != 2 { return }
        xs[0] = i
    }
}
```

This program requires two elements and stops on failure. If both success
and failure can continue, the number of possible paths can grow quickly.
Vet can prove independent iterations together when the same storage facts
hold at the start of the next iteration. Keep the intended failure behavior.

### Repeated map insertion

<!-- contract: map-loop -->
```thor
package main
main :: proc() {
    m := make(map[int]int)
    defer delete(m)
    for i in 0..<1000 { m[i] = i }
    for key, value in m { _ = key + value }
}
```

No address into the map survives an insertion. A proof can describe this
invariant once, regardless of how many keys are inserted. If an entry
address is needed later, perform a fresh lookup and check for absence.

### Borrowed words

<!-- contract: words -->
```thor
package main
import "core:strings"
main :: proc() {
    text ~:= f"score {2}"
    words := strings.fields(text)
    defer delete(words)
    if len(words) > 0 { _ = len(words[0]) }
    for word in words { _ = len(word) }
}
```

Keep both the outer slice and the original text alive while using a word.
The tests also cover literals, process arguments and the standard
`split`, `split_n` and `split_lines` operations. A word that needs to
outlive a temporary source needs independent storage.

### File data on an error path

<!-- contract: file -->
```thor
package main
import "core:os"
main :: proc() {
    data, err := os.read_entire_file("input.txt", context.allocator)
    defer delete(data)
    if err != nil { return }
    view := data[:]
    if len(view) > 0 { _ = view[0] }
}
```

A partial read can return storage as well as an error. Register cleanup
before taking the error exit. The test only vets this example and requires
a reviewed native SDK. Standard package startup is currently checked against
specific source snapshots on native macOS and Linux, arm64 and amd64.
A different SDK, cross-target, `-define:` setting or `-disable-assert` can
leave that startup proof unavailable. `-no-bounds-check` removes a separate
assumption of the project proof.

## How to interpret a limit

With `--unverified -json-errors`, inspect `memory_safety.undetermined`.
Budget events include `limit` and `maximum` alongside the operation and
call chain. Vet explores at most 32 executions of 16,384 steps each. The
structural proof has 4,096 shared steps. Both have a nesting limit of 80.
When path enumeration runs out of room, an independent proof can start
again at `main`. Only a complete proof can close the gap. An unsuccessful
attempt cannot turn a checked prefix into a safe verdict.

For example, a `continue` in a switch skips the rest of the enclosing
loop body. A `break` that exits only the switch can still reach the next
statement. In `main`, an exhaustive search can clear an unverified lifetime
warning on the expression immediately after an `if` or `switch` when every
observed visit jumps past that expression. There must be at least one such
visit. A missing trace, a truncated search or an uncalled helper provides
no such evidence. Cleanup budget stops and possible leaks remain separate.

## Keeping the minimum useful

Run `python3 tools/check_vet_proof.py` with Lean 4 and its standard library
(ownership replay tested with 4.36.0). It checks the proofs and compares
the generated Rust tables and Odin guards with the checked-in files.
After reviewing a model change, pass `--write` to regenerate the decisions.
If shared runtime code changed, review its source profile before updating
the corresponding digest. Rebuild Thor and rerun the source tests. Ordinary
Thor builds require no Lean installation.

For a direct comparison with the built compiler, run

```sh
python3 tools/check_vet_proof.py --compiler rust/target/release/thor-rust
```

Lean generates 40 small plans and predicts a three-way verdict for each.
The driver vets each plan as both `int` and `u8` source. For all 80 files,
it compares the exact verdict, checks the translation against the bytes
and checks access and cleanup. An inconclusive proof alone never
establishes an unsafe trace. No negative case runs. The
[validation record](validation/vet-capability-floor.md) lists the measured
results and the scope of the proof.

Run `python3 tools/test_compiler.py --match 'tests\.test_vet_(capabilities|source_proof|ownership_replay)\.'`.
For a new capability, add a small working example and a variation that
removes one required fact. Check the verdict, cleanup and diagnostic
location separately. Expand the positive cases when a limitation goes
away. Avoid making a harmless example stay undetermined forever.

In CI, use `thor vet --unverified -json-errors` and read the JSON on stderr.
Require a zero exit status **and** `memory_safety.verdict == "safe"` for
access safety. Both safe and undetermined can exit zero. Separately inspect
`memory_safety.leaks.definite`, `memory_safety.leaks.unverified`,
`memory_safety.cleanup_budget_stops` and any remaining lifetime diagnostics.
Zero findings only describe what vet checked and reported.
