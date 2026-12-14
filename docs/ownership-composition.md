# Composing ownership contracts

Use the [nine ownership clauses](vet-capabilities.md#procedure-contracts)
to describe how a procedure treats each slice. An annotation is optional.
Once present, ordinary builds check its body and its callers. A callback type
specifies a requirement that every concrete target has to meet. Neither kind
of annotation generates runtime checks. Run `thor vet` for a separate
whole-project verdict.

## Fields and partial moves

```thor
package main
Part :: struct { scores: []int }
Player :: struct { part: Part, history: []int }

@(contract={.read(p.part.scores), .consume(p.history), .return_view(p.part.scores)})
finish :: proc(p: Player) -> []int {
    delete(p.history)
    return p.part.scores[1:]
}

main :: proc() {
    p := Player{part=Part{scores=make([]int, 3)}, history=make([]int, 2)}
    old := p
    tail := finish(p)
    _ = tail[0]
    p.history = make([]int, 4)
    delete(p.history)
    delete(old.part.scores)
}
```

Give every slice field a permission. Omit scalar fields. Copying a record
copies its headers. After `finish`, both copies of the old history are dead.
The scores remain live. Replacing `p.history` gives only `p` the new owner.
Reading `old.history` or releasing either copy of the old history again is
an error.

Use explicit literals for plain nested records. A table field such as
`g.rows: [][]int` may be initialized by filling each index once with an
independent owner. To prove `.consume(g.rows)`, release each row in a full
traversal, then delete the table. Use `.drain(g.rows)` to leave the outer
slice for the caller. The proof needs all rows to follow the same protocol.

A local record can hold a freshly allocated numeric dynamic array.
Keep only one copy of the dynamic header and pass a slice to helpers.
After `append`, `reserve`, `resize` or `clear`, take a new view before reading.
The checker conservatively expires old views even if capacity was sufficient.
The size proof for reserve and resize currently needs a bounded constant.

## Returning an owner and a view in one record

```thor
package main
Page :: struct { data: []int }
Result :: struct { saved: Page, tail: []int }

@(contract={.read(xs), .return_owned(r.saved.data), .return_view(r.tail, xs)})
prepare :: proc(xs: []int) -> (r: Result) {
    return Result{saved={data=make([]int, 2)}, tail=xs[1:]}
}

main :: proc() {
    input := make([]int, 4)
    result := prepare(input)
    defer delete(result.saved.data)
    _ = result.tail[0]
    delete(input)
    _ = result.saved.data[0]
}
```

Name the single record result in the signature and describe every returned
slice by its full path. Use an explicit return expression. The caller owns
`result.saved.data` and borrows `result.tail`. Deleting `input` invalidates
the tail in **every** shallow copy. It leaves the saved page live.
A deferred field cleanup reads the binding at exit. Replacing the field
does not transfer the old allocation to the defer.

A returned owner may also be a whole `.take` input. In that case the
caller must use the result for cleanup and retire all former aliases.
Two returned owners cannot be different names for one allocation.

## Generic helpers, multiple results and callbacks

```thor
package main
import "core:slice"

@(contract={.read(xs), .return_view(xs)})
Reader :: proc(xs: []int) -> []int

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []$T) -> []T { return xs[1:] }

read_tail :: proc(xs: []int) -> []int { return tail(xs) }

@(contract={.read(xs), .return_view(part, xs), .return_owned(saved)})
split :: proc(xs: []int, read: Reader) -> (part: []int, saved: []int) {
    return read(xs), slice.clone(xs) or_panic
}

main :: proc() {
    data := make([]int, 3)
    view, snapshot := split(data, read_tail)
    _ = view[0]
    delete(data)
    _ = snapshot[0]
    delete(snapshot)
}
```

For several results, put the result name first in each slice clause. Each
owned result needs a distinct allocation and cleanup. Omit scalar results.
For a single result, keep using `.return_owned` or `.return_view(xs)`.

### Specialization and callbacks

```thor
package main
Box :: struct($T: typeid) { value: T }
Item :: struct { values: []int }

@(contract={.read(b.value), .return_view(b.value)})
tail :: proc(b: Box([]$T)) -> []T { return b.value[1:] }

@(contract={.consume(b.value.values)})
dispose :: proc(b: Box(Item)) { delete(b.value.values) }

main :: proc() {
    a := Box(Item){value={values=make([]int, 3)}}
    b := Box([]int){value=a.value.values}
    view := tail(b)
    _ = view[0]
    dispose(a)
}
```

The checker substitutes positional type arguments for direct fields of
plain generic records and tracks the resulting paths. A flat `[]$T`
helper needs scalar elements. For independently allocated rows, declare
`[][]$T` and prove a full drain or cleanup. A flat shallow copy cannot
establish independent row ownership.

Callback types accept record parameters, a named record result or multiple
slice and scalar results. A callback may return a narrower set of sources
for each view. For example, a type promising `.return_view(r.part, p.a, p.b)`
can accept a target returning only `p.a`. Through that interface the caller
must keep **both** inputs live. Every target must fulfill promised ownership
and cleanup and stay within the permitted writes and exclusive borrows.

Use a known procedure, a constant alias or an explicitly typed local
such as `f: Reader = first`. Every assignment to `f` must satisfy `Reader`,
including assignments on branches and before the first call. Nil, unknown
or escaping targets and conditional callback effects need another design.

## Iterators and recursion

A cursor can be a plain record holding a slice. An advance operation with
`.read(c.remaining)` and `.return_view(rest.remaining, c.remaining)` can
return a record containing `c.remaining[1:]`. A loop can replace its cursor
when the new fields preserve the same ownership and loan identities.
Changing the backing store in the loop needs a separate proof.

```thor
package main

@(contract={.read(xs)})
total :: proc(xs: []int) -> int {
    if len(xs) == 0 { return 0 }
    return xs[0] + total(xs[1:])
}

main :: proc() {
    data := make([]int, 32)
    _ = total(data)
    delete(data)
}
```

Direct and mutually recursive calls can reuse declared read, write, exclusive or consume
effects for a scalar or void result. The checker validates the arguments
again at each call site and verifies every exit. A consuming helper must
release on the base path too. For a recursive borrowed result, use the
[single-origin tail form](vet-capabilities.md#procedure-contracts).
These rules cover finite returning calls. They do not prove termination,
stack capacity or the absence of a bounds trap. Recursive graph
mutation and ownership that depends on an arbitrary recursive result can
still require restructuring.

## Library operations on flat scalar slices

| Operation | Checked effect |
| --- | --- |
| `len(xs)`, `slice.equal(a,b)`, `basic.sum(xs)` | Read the input headers or elements. |
| `copy(dst,src)` | Read the source and write the destination. |
| `slice.fill(xs,v)`, `slice.reverse(xs)`, `slice.sort(xs)` | Modify the existing elements. |
| `slice.clone(xs)`, `basic.sorted(xs)` | Return a separate whole owner. Clean up both allocations independently. |

These are `core:slice` and `thor:basic` operations with positional arguments,
the default allocator and default comparison. The compiler resolves package
identity. Vet also checks the reviewed SDK and runtime source profiles.
The implementation of each library remains a trusted boundary. An arbitrary
procedure named `clone` gains no ownership facts from its spelling.

## Single-threaded shared ownership

```thor
package main
import "thor:shared"

main :: proc() {
    a := shared.create(12)
    defer shared.release(a)
    b := shared.retain(a)
    defer shared.release(b)
    weak := shared.downgrade(a)
    defer shared.release(weak)

    writer := shared.try_write(b)
    shared.set(writer, 42)
    shared.release(writer)

    owner := shared.upgrade(weak)
    defer shared.release(owner)
    reader := shared.try_read(owner)
    defer shared.release(reader)
    _ = shared.get(reader)
}
```

Only programs that use this library pay for its checks. Use `create`, `get` and `set` for numbers and Booleans. Keep every operation for a payload type on one thread.
The implementation uses a heap pool per type, recycles slots and releases
the backing arrays when the last ticket closes. Handles carry an index and
generation. Treat their fields as opaque.

* `a` and `b := a` share one ticket. Releasing one invalidates both.
  `retain(a)` gives the same value an independent strong reference.
* `downgrade` creates a weak ticket. `upgrade` can acquire a strong reference
  only while a strong owner exists. A live guard keeps its value accessible
  after the last strong owner leaves, but cannot resurrect that owner.
* `try_read` allows concurrent readers on this thread. `try_write` needs
  exclusive access. A conflict or expired owner returns an invalid handle.
  Check `shared.valid(h)` when failure is possible. On a weak handle this
  tests the ticket itself. Test the result of `upgrade` for the value's lifetime.
* `get` copies a value through a live read or write guard. `set` requires a
  live writer. Misuse traps even with assertions disabled. No operation
  returns a pointer into the pool.
* Release each acquired ticket once. A failed acquisition can safely be
  passed to `release`, so a deferred release works on both outcomes. Vet
  can track local tickets and their aliases. A verified protocol may still
  encounter a runtime borrow conflict. Test the handle before access.

### Shared payloads

```thor
package main
import "thor:shared"

main :: proc() {
    input := make([]int, 3)
    owner := shared.create_copy(&input)
    delete(input)
    reader := shared.try_read(owner)
    shared.release(owner)
    saved := shared.copy_slice(reader)
    shared.release(reader)
    _ = saved[0]
    delete(saved)
}
```

| Operation | Responsibility |
| --- | --- |
| `shared.create_copy(&value)` | Deep-copy a stable source into the heap. The source remains yours. |
| `shared.replace_copy(writer, &value)` | Copy first, then release the old graph. Requires a live writer. |
| `shared.snapshot(guard)` | Return an independent, heap-owned graph root. Release the intact graph **once** with `shared.free_snapshot(root)`. Never delete individual fields. |
| `shared.copy_slice(guard)` | For numeric or Boolean slices, return a separate slice in the current allocator. Use `delete`. |
| `shared.create_child(owner)` | Store a separate strong ticket in a new parent. The caller keeps its ticket. |
| `shared.child(guard)` | Acquire an independent strong ticket to that child. Release it separately. |

A guard pins the payload until it closes. Weak tickets cannot resurrect
the payload. Parent links are immutable. Keep child handles separate
from copied data graphs. Copying a handle as data copies the ticket bits
and does not retain it.

Graph operations follow the [deep-copy rules](deepclone.md). Invalid inputs,
unsupported graphs and allocation failures can trap. The runtime can copy
a wider range of stable graphs than vet can prove. The structural checker
tracks plain records of scalars and flat slices, their nested fields,
independent snapshots, numeric slice copies and retained child tickets.
Checks such as `if first.values[0] != 7 || second.values[0] != 11 { panic("unexpected copy") }`
can read both snapshots. For `||`, the second read happens only if the
first test is false. For `&&`, it happens only if the first test is true.
Keep both snapshots live through the check and free each one on every
normal exit. A built-in `panic` with a literal message supplies no evidence
of cleanup. Test a transfer flag directly when deciding who should free an
allocation, since a combined Boolean can lose that information.

Cycles, mutable ownership graphs, arbitrary maps of owning records and
changing allocation boundaries may still need a different representation.

The library provides no synchronization or automatic cycle collection. The [proof boundary](validation/vet-ownership.md)
describes which abstract rules are machine checked.

## Named slice results and workers

Returning through a named slice result uses its value at the return,
including a bare return. Assign a live view of a declared source or a whole
fresh owner on every path. Deferred cleanup cannot invalidate that result.
In generic records, a scalar specialization can contain a slice or a table
of independently owned rows. A pointer specialization needs separate evidence.

Use [checked workers](../runtime/workers/README.md) for borrowing, moving complete records
and dividing slices between threads. The checker tracks underlying owners
through nested jobs and helper calls. Use synchronized cells for shared values,
snapshots for independent graph copies and atomic counters for integers. Worker callbacks cannot use the single-threaded
shared pool. Worker contracts follow the operations themselves, so the compiler
checks ordinary calls even when there are no explicit annotations.
