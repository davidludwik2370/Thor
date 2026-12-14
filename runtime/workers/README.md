# Checked workers

Import `"thor:workers"` as a namespace. The compiler checks the worker,
the procedure that starts it and the ownership obligations of callers.
No extra attribute or vet flag is needed. Vet additionally checks the
whole program and the runtime package it relies on.

## Give a worker a slice

```thor
package main
import w "thor:workers"

bump :: proc(xs: []int) { xs[0] += 1 }

main :: proc() {
    xs := make([]int, 4)
    task := w.split_write(xs, 2, bump)
    w.wait(task)
    if xs[0] != 1 || xs[2] != 1 { panic("split") }
    delete(xs)
}
```

Here each invocation receives two elements. The left half runs on the
worker, the right half on the caller. The cut must be between zero and
`len(xs)`, inclusive. An empty half still gets a call. Use a callback
that handles empty slices for endpoint cuts.

| Operation | Who may access the allocation? | How to finish |
| --- | --- | --- |
| `j := w.spawn(xs, bump)` | Only the worker. Pass the whole owner. Old aliases stay invalid even after joining. | `ys := w.join(j)` gives back the same allocation. Use or release `ys`. |
| `j := w.read(xs, inspect)` | The caller and any number of read-only workers may read. | `w.wait(j)` once per job before editing, transferring or freeing. |
| `j := w.write(xs, bump)` | Only the worker. The caller retains ownership. | `w.wait(j)` before any further access. |
| `j := w.split_write(xs, cut, bump)` | Each invocation can write its own half. | `w.wait(j)` before accessing the original allocation. |

A scoped borrow can use a view. The checker reserves the **entire backing
allocation** until completion. Use the range or partition operations for disjoint writes.
Two unrelated subslice expressions don't establish disjointness.
A deferred wait works if it runs before cleanup. Register `defer delete(xs)`
first and `defer w.wait(j)` second.

## Split work and pass records

Use `w.partition(xs, parts, action)` for a runtime split. It waits before
returning. For positive `parts` it makes up to `min(parts, len(xs))` nonempty
chunks. The first chunks get one extra element when the length does not
divide evenly. An empty input makes zero calls. A nonpositive count traps.

For an inline reduction, a helper can fill a local fixed array of records,
call `partition` on a slice of it, then combine the records and return a
value. The compiler checks the action and its helpers. Every field in the
array must contain only inline values for this rule. A helper with only
value inputs and outputs can establish the partition's lifetime locally.
Storing a view in a global or returning a view of the local array fails
the check.

To keep several jobs in flight, use `w.write_range(xs, lo, hi, action)` with
constant half-open bounds on a whole slice. A second job on the same owner
needs a disjoint interval. Each job needs its own wait. Parent access to
the allocation resumes after **all** jobs finish. Endpoints are checked
at runtime even in unchecked builds. An empty range still invokes the action.

```thor
package main
import w "thor:workers"

bump :: proc(xs: []int) {
    for i in 0..<len(xs) { xs[i] += 1 }
}

main :: proc() {
    a := make([]int, 7)
    w.partition(a, 3, bump)
    left := w.write_range(a, 0, 2, bump)
    right := w.write_range(a, 2, 7, bump)
    w.wait(right)
    w.wait(left)
    if a[1] != 2 || a[6] != 2 { panic("partition") }
    delete(a)
}
```

A worker may start another checked worker. Every nested loan ends inside
the borrowing scope, including on early returns. A helper may lend a slice
parameter or a slice of a local array. A helper cannot move a borrowed
parameter. Callers must keep conflicting arguments separate.

For a record, the compiler checks every storage field recursively, including
nested records and concrete type arguments. Repeated aliases are allowed
for reads. A write needs independent storage for every writable field. A
move needs a distinct whole owner for each field, and joining gives the
caller the cleanup obligation for **each** returned owner. Old aliases
remain invalid. Slice elements may themselves be inline records containing
only supported scalar data, nested inline records and fixed arrays.

## Send a message

```thor
package main
import w "thor:workers"

bump :: proc(xs: []u16) { xs[0] += 1 }

main :: proc() {
    ch := w.channel(u16)
    task := w.listen(ch, bump)
    data := make([]u16, 1)
    data[0] = 41
    w.send(ch, data)
    result := w.join(task)
    if result[0] != 42 { panic("delivery") }
    delete(result)
}
```

`w.channel()` carries an `[]int` and `w.channel(T)` carries an `[]T`.
Use `w.message(T)` to send a value of type `T` itself, including a record.
Set up one listener, send once and join the listener. Sending moves the
owners. Joining releases the channel and returns the processed value.
Before sending, `w.cancel(ch, task)` wakes and joins the matching listener
without invoking its callback. Cancellation closes both handles.

## Queue independent producers

```thor
package main
import w "thor:workers"

Job :: struct { data: []int, delta: int }
compute :: proc(job: Job) { job.data[0] += job.delta }

main :: proc() {
    q := w.queue(Job, 2)
    a := Job{make([]int, 1), 3}
    b := Job{make([]int, 1), 5}
    w.submit(q, a, compute)
    w.submit(q, b, compute)
    first := w.receive(q)
    second := w.receive(q)
    w.close(q)
    if first.data[0] != 3 || second.data[0] != 5 { panic("order") }
    delete(first.data)
    delete(second.data)
}
```

The parent owns the ring. Each submission starts a producer on its own
moved payload. `receive` waits for the oldest outstanding producer and
returns its owners in submission order. Capacity is a positive compile-time
constant. A full queue cannot accept another submission, an empty queue
cannot receive, and closing requires zero pending results. Both arms of
a branch must agree on occupancy at a merge. Loops must restore occupancy
on each back edge. Arbitrary threads cannot concurrently push or pop.

## Share synchronized state

```thor
package main
import w "thor:workers"

increment :: proc(c: w.Cell) {
    g := w.lock(c)
    defer w.unlock(g)
    w.set(g, w.get(g) + 1)
}

main :: proc() {
    c := w.cell(41)
    defer w.release(c)
    j := w.start_cell(c, increment)
    w.wait(j)
    r := w.read_lock(c)
    defer w.unlock(r)
    if w.get(r) != 42 { panic("cell") }
}
```

* `w.cell(value)` creates a `w.Shared(T)` for a scalar or inline record.
  `w.Cell` abbreviates `w.Shared(int)`. Read with `get`, edit the local
  copy and call `set` to replace the value.
  `lock` grants exclusive access and `read_lock`
  allows concurrent readers. Each guard keeps the cell allocated until
  `unlock`. Only a writer may call `set`. Locks can block.
* `retain` creates a separate strong reference. `downgrade` creates a weak
  reference. `upgrade` returns a strong handle if an owner survives. Check
  `valid` before using the result. Release the returned handle even if the
  upgrade failed. A guard alone cannot revive an expired cell. The reference
  counts use a mutex.
* `c := w.counter(0)` provides an integer with sequentially consistent
  `load(c)`, `store(c, value)` and `add(c, delta)`. Use `add` for an atomic
  increment. A load followed by a store is two separate operations.
  `exchange`, `fetch_add`, `fetch_sub`, `fetch_and`, `fetch_or` and
  `fetch_xor` return the old integer. `compare_exchange(c, old, new)`
  replaces a matching value and returns whether it succeeded.
  Pass a `proc(c: w.Counter)` to `w.start_counter(c, action)`.
* `start_cell` and `start_counter` keep their own reference until the
  callback returns. The callback borrows that reference. Wait once for the
  job and release the caller's handle once. Assigning an existing job,
  guard or handle to another name never creates a new obligation.

## Protect records containing slices

Import `thor:worker_copy` for deep copies. Keeping this import separate
lets ordinary workers build without the graph library.

```thor
package main
import w "thor:workers"
import snap "thor:worker_copy"

Box :: struct { data: []int }

increment :: proc(c: w.Shared(^Box)) {
    g := w.lock(c)
    defer w.unlock(g)
    copy := snap.snapshot(g)
    defer snap.free_snapshot(copy)
    copy.data[0] += 1
    snap.replace_copy(g, copy)
}

main :: proc() {
    box := Box{make([]int, 1)}
    c := snap.cell_copy(&box)
    delete(box.data)
    j := w.start_cell(c, increment)
    w.wait(j)
    g := w.read_lock(c)
    result := snap.snapshot(g)
    w.unlock(g)
    w.release(c)
    if result.data[0] != 1 { panic("snapshot") }
    snap.free_snapshot(result)
}
```

`cell_copy`, `snapshot` and `replace_copy` each allocate an independent
deep copy. The caller still owns the source. Only a writer can replace
the protected value. Each snapshot outlives its guard and needs one
`free_snapshot`. Never delete individual fields. For a borrowed guard
parameter use `w.Read_Guard(T)` or `w.Write_Guard(T)` and leave unlocking
to the owner.

## Limits

Use supported stable slices and fully initialized records, known package-level
procedures, positional arguments and direct package calls. Dynamic arrays,
opaque references, untracked pointers and records of arbitrary handles
cannot cross these boundaries. Worker bodies and their helpers must have checkable effects.
Shared mutable globals, the single-threaded
`thor:shared` pool, and callbacks that free or keep borrowed input are
outside this interface. Use the checked operations to access handles.
The raw Odin implementation depends on Thor enforcing this discipline.

The runtime may execute work inline when it cannot create a thread.
A fallback channel executes the listener at join after delivery. Thread
identity, scheduling order and actual parallel execution are unspecified.
The checks cover storage lifetimes and conflicting accesses under checked
bounds and valid inputs. They do not establish progress, freedom from
deadlock, arbitrary raw thread protocols or general Rust trait compatibility.

See the [paired Rust tests](../../tests/test_safe_rust_compatibility.py),
[worker regressions](../../tests/test_worker_contracts.py) and
[formal model](../../proofs/VetWorkers.lean).
