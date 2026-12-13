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

The generic rule covers flat slices of scalar elements. A specialization with
owning elements needs a separate ownership proof. Use a known target or a
constant alias for the callback. Requiring write or exclusive access through
a read-only callback type is an error, even if the callback happens never to
be called. A consuming signature must consume. Borrowed results must come
from the allowed inputs. Nil, mutable or escaping targets, callbacks with
conditional effects and arbitrary generic containers remain outside this rule.

## Direct recursion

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

A direct self call can reuse the declared read, write, exclusive or consume
effects for a scalar or void result. The checker validates the arguments
again at each call site and verifies every exit. A consuming helper must
release on the base path too. For a recursive borrowed result, use the
[single-origin tail form](vet-capabilities.md#procedure-contracts).
These rules cover finite returning calls. They do not prove termination,
stack capacity or the absence of a bounds trap. Mutual recursion, graph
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

Only programs that use this library pay for its checks. It supports numeric
and Boolean values. Keep every operation for a payload type on one thread.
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

The library provides no synchronization, automatic cycle collection or
implicit ownership of nested allocations. The [proof boundary](validation/vet-ownership.md)
describes which abstract rules are machine checked.
