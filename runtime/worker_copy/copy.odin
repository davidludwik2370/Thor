// Opt in to graph copies without adding graph dependencies to plain workers.
package worker_copy

import "base:runtime"
import "thor:graph"
import w "thor:workers"

// Only independent graph copies cross the lock. The single-threaded shared
// pool is never involved. The heap allocator is independent of thread context.
@(private="file")
clone_value :: proc(source:^$T) -> ^T {
    if source==nil {panic("nil worker payload")}
    heap:=runtime.heap_allocator()
    value,err:=graph.deepclone(source,heap,heap)
    if err!=.None {panic("cannot copy worker payload")}
    return value
}

cell_copy :: proc(source:^$T) -> w.Shared(^T) {
    return w.cell(clone_value(source),free_snapshot)
}

@(private="file")
read_copy :: proc(g:w.Read_Guard(^$T)) -> ^T {return clone_value(g.node.value)}
@(private="file")
write_copy :: proc(g:w.Write_Guard(^$T)) -> ^T {return clone_value(g.node.value)}
snapshot :: proc {read_copy,write_copy}

free_snapshot :: proc(value:^$T) {
    heap:=runtime.heap_allocator()
    err:=graph.deepfree(value,heap,heap)
    if err!=.None {panic("cannot free worker snapshot")}
}

replace_copy :: proc(g:w.Write_Guard(^$T), source:^T) {
    fresh:=clone_value(source)
    previous:=g.node.value
    g.node.value=fresh
    free_snapshot(previous)
}
