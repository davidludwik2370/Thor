// Single-threaded checked borrowing. Compound payloads cross the cell
// boundary by deep copy or by a separately retained ticket.
package shared

import "base:intrinsics"
import "base:runtime"
import "thor:graph"

Kind :: enum { Strong, Weak, Read, Write }

// Copying a handle aliases its ticket. Use retain for a new strong reference.
Handle :: struct($T: typeid, $K: Kind) {
    index: int,
    generation: u64,
}

@(private="file")
Ticket :: struct {
    generation: u64,
    kind: Kind,
    cell, next: int,
}

@(private="file")
Cell :: struct($T: typeid) {
    value: T,
    strong, readers, tickets, next: int,
    writing: bool,
}

@(private="file")
Pool :: struct($T: typeid) {
    cells: [dynamic]Cell(T),
    tickets: [dynamic]Ticket,
    free_cell, free_ticket, active: int,
    generation: u64,
}

// A pool is specific to a payload type. It releases both backing arrays
// when the last ticket closes. The generation counter survives reclamation.
@(private="file")
pool_for :: proc($T: typeid) -> ^Pool(T) {
    @(static) pool: Pool(T)
    return &pool
}

@(private="file")
issue :: proc(pool: ^Pool($T), cell: int, $K: Kind) -> Handle(T, K) {
    if pool.generation == max(u64) { panic("shared handle generations exhausted") }
    i := pool.free_ticket - 1
    if i < 0 {
        i = len(pool.tickets)
        context.allocator = runtime.heap_allocator()
        count, err := append(&pool.tickets, Ticket{})
        if err != .None || count != 1 { panic("cannot allocate a shared ticket") }
    } else {
        pool.free_ticket = pool.tickets[i].next
    }
    pool.generation += 1
    pool.tickets[i] = Ticket{generation=pool.generation, kind=K, cell=cell}
    pool.active += 1
    c := &pool.cells[cell]
    c.tickets += 1
    when K == .Strong { c.strong += 1 }
    when K == .Read { c.readers += 1 }
    when K == .Write { c.writing = true }
    return {i, pool.generation}
}

// Create a strong reference. Storage uses the heap and never a scratch allocator.
create :: proc(value: $T) -> Handle(T, .Strong)
where intrinsics.type_is_numeric(T) || T == bool {
    return store(value)
}

@(private="file")
store :: proc(value: $T) -> Handle(T, .Strong) {
    pool := pool_for(T)
    i := pool.free_cell - 1
    if i < 0 {
        i = len(pool.cells)
        context.allocator = runtime.heap_allocator()
        count, err := append(&pool.cells, Cell(T){})
        if err != .None || count != 1 { panic("cannot allocate a shared cell") }
    } else {
        pool.free_cell = pool.cells[i].next
    }
    pool.cells[i] = Cell(T){value=value}
    return issue(pool, i, .Strong)
}

@(private="file")
lookup :: proc(h: Handle($T, $K)) -> int {
    pool := pool_for(T)
    if h.generation == 0 || h.index < 0 || h.index >= len(pool.tickets) { return -1 }
    ticket := pool.tickets[h.index]
    if ticket.generation != h.generation || ticket.kind != K { return -1 }
    return ticket.cell
}

// Check whether the ticket is open. A live weak ticket can refer to an expired value.
valid :: proc(h: Handle($T, $K)) -> bool {
    return lookup(h) >= 0
}

// Acquire an independent strong ticket, or an invalid handle for a stale input.
retain :: proc(h: Handle($T, .Strong)) -> Handle(T, .Strong) {
    i := lookup(h)
    if i < 0 { return {} }
    return issue(pool_for(T), i, .Strong)
}

// Acquire a weak ticket. It cannot keep the value alive.
downgrade :: proc(h: Handle($T, .Strong)) -> Handle(T, .Weak) {
    i := lookup(h)
    if i < 0 { return {} }
    return issue(pool_for(T), i, .Weak)
}

// Attempt to acquire a strong ticket. Zero strong owners is permanent.
upgrade :: proc(h: Handle($T, .Weak)) -> Handle(T, .Strong) {
    i := lookup(h)
    pool := pool_for(T)
    if i < 0 || !can_upgrade(pool.cells[i].strong != 0, false, false) { return {} }
    return issue(pool, i, .Strong)
}

// Readers can coexist. A live writer makes this return an invalid handle.
try_read :: proc(h: Handle($T, .Strong)) -> Handle(T, .Read) {
    i := lookup(h)
    pool := pool_for(T)
    if i < 0 || !can_read(true, false, pool.cells[i].writing) { return {} }
    return issue(pool, i, .Read)
}

// An active reader or writer makes this return an invalid handle.
try_write :: proc(h: Handle($T, .Strong)) -> Handle(T, .Write) {
    i := lookup(h)
    pool := pool_for(T)
    if i < 0 || !can_write(true, pool.cells[i].readers != 0, pool.cells[i].writing) { return {} }
    return issue(pool, i, .Write)
}

// Read a copy through a live guard. A stale guard is an error in all builds.
get :: proc(h: Handle($T, $K)) -> T
where (K == .Read || K == .Write) && (intrinsics.type_is_numeric(T) || T == bool) {
    i := lookup(h)
    if i < 0 { panic("shared.get needs a live read or write guard") }
    return pool_for(T).cells[i].value
}

// Replace the value through the exclusive guard.
set :: proc(h: Handle($T, .Write), value: T)
where intrinsics.type_is_numeric(T) || T == bool {
    i := lookup(h)
    if i < 0 { panic("shared.set needs a live write guard") }
    pool_for(T).cells[i].value = value
}

// End a borrow or drop one reference. Copies become invalid together.
// Releasing an invalid handle does nothing, including failed acquisitions.
release :: proc(h: Handle($T, $K)) {
    i := lookup(h)
    if i < 0 { return }
    pool := pool_for(T)
    c := &pool.cells[i]
    when K == .Strong { c.strong -= 1 }
    when K == .Read { c.readers -= 1 }
    when K == .Write { c.writing = false }
    c.tickets -= 1
    // Weak tickets never pin the payload or destroy it a second time.
    when K != .Weak {
        if unpinned(c.strong != 0, c.readers != 0, c.writing) {
            when intrinsics.type_is_pointer(T) {
                free_snapshot(c.value)
            } else when intrinsics.type_is_struct(T) {
                // The only stored struct type is a retained child ticket.
                release(c.value)
            }
            c.value = {}
        }
    }
    if c.tickets == 0 {
        c.next = pool.free_cell
        pool.free_cell = i + 1
    }
    pool.tickets[h.index] = Ticket{next=pool.free_ticket}
    pool.free_ticket = h.index + 1
    pool.active -= 1
    if pool.active == 0 {
        delete(pool.tickets)
        delete(pool.cells)
        pool^ = Pool(T){generation=pool.generation}
    }
}

@(private="file")
clone_payload :: proc(source: ^$T) -> ^T {
    if source == nil { panic("shared copy needs a live source") }
    heap := runtime.heap_allocator()
    value, err := graph.deepclone(source, heap, heap)
    if err != .None { panic("cannot copy shared payload") }
    return value
}

// Take an independent deep copy of a stable graph. The caller keeps the input.
create_copy :: proc(source: ^$T) -> Handle(^T, .Strong) {
    return store(clone_payload(source))
}

// Read an independent graph. Release it once with free_snapshot.
snapshot :: proc(h: Handle(^$T, $K)) -> ^T where K == .Read || K == .Write {
    i := lookup(h)
    if i < 0 { panic("shared.snapshot needs a live guard") }
    return clone_payload(pool_for(^T).cells[i].value)
}

// Free a complete, independently owned snapshot with its original allocator.
free_snapshot :: proc(value: ^$T) {
    heap := runtime.heap_allocator()
    err := graph.deepfree(value, heap, heap)
    if err != .None { panic("cannot release shared snapshot") }
}

// Copy a numeric slice out as an ordinary slice owned by the caller.
copy_slice :: proc(h: Handle(^[]$T, $K)) -> []T
where (K == .Read || K == .Write) && (intrinsics.type_is_numeric(T) || T == bool) {
    i := lookup(h)
    if i < 0 { panic("shared.copy_slice needs a live guard") }
    src := pool_for(^[]T).cells[i].value^
    dst, err := make([]T, len(src))
    if err != .None { panic("cannot allocate shared slice copy") }
    copy(dst, src)
    return dst
}

// Replace the stored graph with a deep copy. Existing snapshots are independent.
replace_copy :: proc(h: Handle(^$T, .Write), source: ^T) {
    i := lookup(h)
    if i < 0 { panic("shared.replace_copy needs a live writer") }
    fresh := clone_payload(source)
    c := &pool_for(^T).cells[i]
    previous := c.value
    c.value = fresh
    free_snapshot(previous)
}

// Hold a separate strong reference. There is no mutable child link.
create_child :: proc(h: Handle($T, .Strong)) -> Handle(Handle(T, .Strong), .Strong) {
    owned := retain(h)
    if !valid(owned) { return {} }
    return store(owned)
}

// Acquire an independent reference to a child, never the parent's ticket.
child :: proc(h: Handle(Handle($T, .Strong), $K)) -> Handle(T, .Strong)
where K == .Read || K == .Write {
    i := lookup(h)
    if i < 0 { return {} }
    return retain(pool_for(Handle(T, .Strong)).cells[i].value)
}
