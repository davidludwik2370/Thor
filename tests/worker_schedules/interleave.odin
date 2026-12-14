// Synchronization belongs to this test driver only. The queue, guards,
// atomic operations, thread launcher and joins are the production package.
package main

import "core:sync"
import w "thor:workers"

Lane :: struct {
    index: int,
    start, done: sync.Sema,
    old: int,
}

parent: int
counter: w.Counter
cell: w.Cell

produce :: proc(l: ^Lane) {
    // An inline fallback cannot wait on the thread that invoked it.
    if sync.current_thread_id() == parent { panic("native worker required") }
    sync.sema_wait(&l.start)
    l.old = w.fetch_add(counter, 1 << uint(l.index))
    sync.sema_post(&l.done)
    sync.sema_wait(&l.start)
    guard := w.lock(cell)
    prior := w.get(guard)
    w.set(guard, 10*prior + l.index + 1)
    w.unlock(guard)
    sync.sema_post(&l.done)
}

check_order :: proc(order: [6]int) {
    lanes: [3]Lane
    counter = w.counter(0)
    cell = w.cell(0)
    queue := w.queue(^Lane, 3)
    for &lane, i in lanes {
        lane.index = i
        w.submit(queue, &lane, produce)
    }
    // An acknowledgement separates successive operations. No sleeps or
    // assumptions about which OS thread wins the next scheduling decision.
    seen: [3]int
    total, digits := 0, 0
    for i in order {
        lane := &lanes[i]
        sync.sema_post(&lane.start)
        sync.sema_wait(&lane.done)
        if seen[i] == 0 {
            if lane.old != total { panic("fetch returned the wrong old value") }
            total += 1 << uint(i)
        } else {
            digits = digits*10 + i + 1
        }
        seen[i] += 1
        actual := w.load(counter)
        g := w.read_lock(cell)
        stored := w.get(g)
        w.unlock(g)
        if actual != total || stored != digits { panic("intermediate state") }
    }
    for &lane in lanes {
        result := w.receive(queue)
        if result != &lane { panic("received in completion order") }
    }
    w.close(queue)
    w.release(cell)
    w.release(counter)
}

main :: proc() {
    parent = sync.current_thread_id()
    count := 0
    // Each lane appears exactly twice, first for the atomic operation
    // and then for its guarded write. There are 6! / (2!^3) orders.
    for code in 0..<729 {
        n := code
        order: [6]int
        visits: [3]int
        for &step in order {
            step = n % 3
            visits[step] += 1
            n /= 3
        }
        if visits[0] == 2 && visits[1] == 2 && visits[2] == 2 {
            check_order(order)
            count += 1
        }
    }
    if count != 90 { panic("missing schedule") }
}
