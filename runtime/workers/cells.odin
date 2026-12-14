// Strong references, weak references and guards own separate lifetime
// reservations. All handle fields are private to this checked implementation.
package workers

import "base:runtime"
import "core:sync"
import "base:intrinsics"

@(private="file")
Node :: struct($T:typeid) {
    refs: sync.Mutex,
    strong, pins: int,
    rw: sync.RW_Mutex,
    value: T,
    dispose: (proc(T) when intrinsics.type_is_pointer(T) else struct{}),
}

Shared :: struct($T:typeid) {node:^Node(T)}
Weak_Ref :: struct($T:typeid) {node:^Node(T)}
Read_Guard :: struct($T:typeid) {node:^Node(T)}
Write_Guard :: struct($T:typeid) {node:^Node(T)}

// Preserve the integer API.
Cell :: Shared(int)
Weak :: Weak_Ref(int)
Reader :: Read_Guard(int)
Writer :: Write_Guard(int)

@(private="file")
allocate :: proc(value:$T) -> ^Node(T) {
    context.allocator = runtime.heap_allocator()
    n, err := new(Node(T))
    if err != nil { panic("cannot allocate a cell") }
    n.strong = 1
    n.value = value
    return n
}

// Create a reference-free value cell with a reader/writer lock.
cell :: proc(value:$T, dispose:proc(T)=nil) -> Shared(T) {
    // Only the native worker_copy package supplies the disposal callback.
    // Thor callers use the checked, single-argument value form.
    n:=allocate(value)
    when intrinsics.type_is_pointer(T) {
        if dispose==nil { panic("missing worker cell disposal") }
        n.dispose=dispose
    }
    return {n}
}

@(private="file")
reserve_ref :: proc(n:^Node($T), strong:bool) -> ^Node(T) {
    if n == nil {return nil}
    sync.mutex_lock(&n.refs)
    defer sync.mutex_unlock(&n.refs)
    if strong && n.strong==0 {return nil}
    if n.strong==max(int) || n.pins==max(int) {panic("too many cell references")}
    if strong {n.strong+=1} else {n.pins+=1}
    return n
}

@(private="file")
drop_ref :: proc(n:^Node($T), strong:bool) {
    if n==nil {return}
    sync.mutex_lock(&n.refs)
    if strong {n.strong-=1} else {n.pins-=1}
    last := n.strong==0 && n.pins==0
    sync.mutex_unlock(&n.refs)
    if last {
        when intrinsics.type_is_pointer(T) {n.dispose(n.value)}
        free(n, runtime.heap_allocator())
    }
}

// Each successful retain needs a separate release.
retain :: proc(c:Shared($T)) -> Shared(T) { return {reserve_ref(c.node,true)} }
downgrade :: proc(c:Shared($T)) -> Weak_Ref(T) { return {reserve_ref(c.node,false)} }

// The result is invalid if no strong references remain.
upgrade :: proc(w:Weak_Ref($T)) -> Shared(T) { return {reserve_ref(w.node,true)} }
valid :: proc(c:Shared($T)) -> bool { return c.node!=nil }

@(private="file")
drop_cell :: proc(c:Shared($T)) { drop_ref(c.node,true) }
@(private="file")
drop_weak :: proc(c:Weak_Ref($T)) { drop_ref(c.node,false) }

release :: proc {drop_cell,drop_weak,drop_counter}

@(private="file")
pin :: proc(c:Shared($T)) -> ^Node(T) {
    n:=reserve_ref(c.node,false)
    if n==nil {panic("check workers.valid after upgrade")}
    return n
}

// An exclusive guard provides mutex semantics. No pointer escapes the guard.
lock :: proc(c:Shared($T)) -> Write_Guard(T) {
    n:=pin(c)
    sync.rw_mutex_lock(&n.rw)
    return {n}
}

// A shared guard excludes writers until unlock.
read_lock :: proc(c:Shared($T)) -> Read_Guard(T) {
    n:=pin(c)
    sync.rw_mutex_shared_lock(&n.rw)
    return {n}
}

@(private="file")
read_value :: proc(g:Read_Guard($T)) -> T where !intrinsics.type_is_pointer(T) { return g.node.value }
@(private="file")
write_value :: proc(g:Write_Guard($T)) -> T where !intrinsics.type_is_pointer(T) { return g.node.value }

get :: proc {read_value,write_value}
set :: proc(g:Write_Guard($T),v:T) where !intrinsics.type_is_pointer(T) { g.node.value=v }

@(private="file")
unlock_reader :: proc(g:Read_Guard($T)) {
    sync.rw_mutex_shared_unlock(&g.node.rw)
    drop_ref(g.node,false)
}
@(private="file")
unlock_writer :: proc(g:Write_Guard($T)) {
    sync.rw_mutex_unlock(&g.node.rw)
    drop_ref(g.node,false)
}
unlock :: proc {unlock_reader,unlock_writer}

@(private="file")
Cell_Task :: struct($T:typeid) { cell: Shared(T), action: proc(Shared(T)) }
@(private="file")
run_cell :: proc(t:Cell_Task($T)) {
    defer release(t.cell)
    t.action(t.cell)
}

// The worker borrows a separate retained strong reference until it returns.
start_cell :: proc(c:Shared($T),action:proc(Shared(T))) -> Job(Cell_Task(T),false) {
    if !valid(c) {panic("check workers.valid after upgrade")}
    return launch(Cell_Task(T){retain(c),action},run_cell,false)
}


// Counters never expose the ordinary guarded accessors. Loads, stores
// and additions are sequentially consistent even in unchecked builds.
Counter :: struct { node: ^Node(int) }
counter :: proc(value:int) -> Counter { return {allocate(value)} }
load :: proc(c:Counter) -> int {return sync.atomic_load(&c.node.value)}
store :: proc(c:Counter,v:int) {sync.atomic_store(&c.node.value,v)}
add :: proc(c:Counter,delta:int) {_ = sync.atomic_add(&c.node.value,delta)}

@(private="file")
drop_counter :: proc(c:Counter) {drop_ref(c.node,true)}
@(private="file")
Counter_Task :: struct { counter: Counter, action: proc(Counter) }
@(private="file")
run_counter :: proc(t:Counter_Task) {
    defer release(t.counter)
    t.action(t.counter)
}
start_counter :: proc(c:Counter,action:proc(Counter)) -> Job(Counter_Task,false) {
    t:=Counter_Task{Counter{reserve_ref(c.node,true)},action}
    return launch(t,run_counter,false)
}

// Sequentially consistent read-modify-write operations. No direct atomic
// payload address or weaker ordering is exposed.
exchange :: proc(c:Counter,value:int) -> int {return sync.atomic_exchange(&c.node.value,value)}
compare_exchange :: proc(c:Counter,expected,desired:int) -> bool {
    _,ok:=sync.atomic_compare_exchange_strong(&c.node.value,expected,desired)
    return ok
}
fetch_add :: proc(c:Counter,delta:int) -> int {return sync.atomic_add(&c.node.value,delta)}
fetch_sub :: proc(c:Counter,delta:int) -> int {return sync.atomic_sub(&c.node.value,delta)}
fetch_and :: proc(c:Counter,mask:int) -> int {return sync.atomic_and(&c.node.value,mask)}
fetch_or :: proc(c:Counter,mask:int) -> int {return sync.atomic_or(&c.node.value,mask)}
fetch_xor :: proc(c:Counter,mask:int) -> int {return sync.atomic_xor(&c.node.value,mask)}
