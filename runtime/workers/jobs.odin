// The Thor front end checks each worker body and binds the job to the
// payload's lifetime. The native package implements the checked protocol.
package workers

import "base:runtime"
import "core:thread"

@(private)
Task :: struct($T:typeid) {
    data: T,
    action: proc(T),
    handle: ^thread.Thread,
}

// A shallow copy aliases this same job. Complete it only once.
Job :: struct($T:typeid, $returns:bool) {
    task: ^Task(T),
}

@(private)
launch :: proc(data:$T, action:proc(T), $returns:bool) -> Job(T, returns) {
    context.allocator = runtime.heap_allocator()
    task, err := new(Task(T))
    if err != nil {panic("cannot allocate a worker")}
    task.data = data
    task.action = action
    when thread.IS_SUPPORTED {
        entry :: proc(t:^thread.Thread) {
            job := (^Task(T))(t.data)
            job.action(job.data)
        }
        t := thread.create(entry)
        if t != nil {
            task.handle = t
            t.data = task
            thread.start(t)
            return {task}
        }
    }
    // Creation failure keeps exactly the same ownership and join contract.
    action(data)
    return {task}
}

@(private)
finish :: proc(j:Job($T,$returns)) -> T {
    context.allocator = runtime.heap_allocator()
    task := j.task
    if task.handle != nil {
        thread.join(task.handle)
        thread.destroy(task.handle)
    }
    data := task.data
    free(task)
    return data
}

// Transfer a whole owner. Only the result of join can be used afterwards.
spawn :: proc(xs:$T, action:proc(T)) -> Job(T,true) {
    return launch(xs, action, true)
}

// Join and recover the original allocation without a copy.
@(private)
join_slice :: proc(j:Job($T,true)) -> T {
    return finish(j)
}

// Borrow shared storage until wait. The callback must only read its argument.
read :: proc(xs:$T, action:proc(T)) -> Job(T,false) {
    return launch(xs, action, false)
}

// Borrow exclusive storage until wait. The callback may edit elements.
write :: proc(xs:$T, action:proc(T)) -> Job(T,false) {
    return launch(xs, action, false)
}

// Apply one action to two disjoint halves. The caller runs the right half.
// The cut is checked explicitly even when compiler bounds checks are disabled.
split_write :: proc(xs:[]$T, cut:int, action:proc([]T)) -> Job([]T,false) {
    if cut < 0 || cut > len(xs) {panic("workers.split_write cut outside slice")}
    left := write(xs[:cut], action)
    action(xs[cut:])
    return left
}

// End a scoped borrow after the worker completes.
wait :: proc(j:Job($T,false)) {
    _ = finish(j)
}

// Ranges use the original owner's coordinates, with an exclusive upper bound.
write_range :: proc(xs:[]$T, lo, hi:int, action:proc([]T)) -> Job([]T,false) {
    if lo<0 || lo>hi || hi>len(xs) {panic("workers.write_range outside slice")}
    return write(xs[lo:hi],action)
}

// Split by quotient and remainder, avoiding an overflowing len(xs)*index.
// The caller handles the last nonempty chunk. All borrows end before return.
partition :: proc(xs:[]$T, parts:int, action:proc([]T)) {
    if parts<=0 {panic("workers.partition needs a positive count")}
    n:=min(parts,len(xs))
    if n==0 {return}
    if n==1 {action(xs);return}
    context.allocator=runtime.heap_allocator()
    if n-1>max(int)/size_of(Job([]T,false)) {panic("too many worker jobs")}
    jobs,err:=make([]Job([]T,false),n-1)
    if err!=nil {panic("cannot allocate worker jobs")}
    defer delete(jobs)
    width,extra:=len(xs)/n,len(xs)%n
    lo:=0
    for i in 0..<n-1 {
        hi:=lo+width+int(i<extra)
        jobs[i]=write(xs[lo:hi],action)
        lo=hi
    }
    action(xs[lo:])
    for job in jobs {wait(job)}
}
