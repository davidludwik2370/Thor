// A one-shot rendezvous. The listener owns its result once the sender
// publishes the payload. Joining retires the entire rendezvous.
package workers

import "base:intrinsics"
import "core:sync"
import "core:thread"
import "base:runtime"

@(private)
Mailbox :: struct($T: typeid) {
    mutex: sync.Mutex,
    ready: sync.Cond,
    sent, cancelled: bool,
    data: T,
    action: proc(T),
    handle: ^thread.Thread,
}

Channel :: struct($T: typeid) { box: ^Mailbox(T) }
Receiver :: struct($T: typeid) { box: ^Mailbox(T) }

// Arm a listener before sending. Each channel carries a single owned slice.
channel :: proc {int_channel, typed_channel}

@(private)
int_channel :: proc() -> Channel([]int) {
    return typed_channel(int)
}

@(private)
typed_channel :: proc($T: typeid) -> Channel([]T)
where intrinsics.type_is_numeric(T) || T==bool {
    return message([]T)
}

// A single checked payload. Channel(int) and Channel([]int) are distinct.
message :: proc($T:typeid) -> Channel(T) {
    box, err := new(Mailbox(T), runtime.heap_allocator())
    if err!=nil {panic("cannot allocate a channel")}
    return {box}
}

// Begin waiting for the sender on a separate worker.
listen :: proc(c:Channel($T),action:proc(T)) -> Receiver(T) {
    context.allocator = runtime.heap_allocator()
    box:=c.box
    box.action=action
    when thread.IS_SUPPORTED {
        receive :: proc(t:^thread.Thread) {
            box:=(^Mailbox(T))(t.data)
            sync.mutex_lock(&box.mutex)
            for !box.sent && !box.cancelled {sync.cond_wait(&box.ready,&box.mutex)}
            cancelled:=box.cancelled
            sync.mutex_unlock(&box.mutex)
            if cancelled {return}
            box.action(box.data)
        }
        t:=thread.create(receive)
        if t!=nil {
            box.handle=t
            t.data=box
            thread.start(t)
        }
    }
    return {box}
}

// Give the armed listener the entire allocation. No per-message allocation.
send :: proc(c:Channel($T),data:T) {
    box:=c.box
    sync.mutex_lock(&box.mutex)
    box.data=data
    box.sent=true
    sync.cond_signal(&box.ready)
    sync.mutex_unlock(&box.mutex)
}

@(private)
join_receiver :: proc(r:Receiver($T)) -> T {
    context.allocator = runtime.heap_allocator()
    box:=r.box
    if box.handle!=nil {
        thread.join(box.handle)
        thread.destroy(box.handle)
    } else {
        // Fallback work must wait for send. Running it in listen would block
        // the sole producer forever on a system without thread support.
        box.action(box.data)
    }
    data:=box.data
    free(box)
    return data
}

// Recover the whole owner from a completed move or message.
join :: proc {join_slice,join_receiver}

// Cancel only before send. Wake the listener and join it before freeing
// the mailbox. The inline fallback has no waiting worker or action to run.
cancel :: proc(c:Channel($T), r:Receiver(T)) {
    context.allocator=runtime.heap_allocator()
    box:=c.box
    if r.box!=box {panic("wrong channel receiver")}
    sync.mutex_lock(&box.mutex)
    if box.sent {panic("channel already sent")}
    box.cancelled=true
    sync.cond_signal(&box.ready)
    sync.mutex_unlock(&box.mutex)
    if box.handle!=nil {
        thread.join(box.handle)
        thread.destroy(box.handle)
    }
    free(box)
}

// Only the parent touches the ring. Each producer receives an independent
// payload and publishes its result by completing its own job. The consumer
// transfers results out in submission order, regardless of completion order.
@(private)
Ring :: struct($T:typeid) {
    entries: []Job(T,true),
    head, used: int,
}

Queue :: struct($T:typeid) {ring:^Ring(T)}

queue :: proc($T:typeid,capacity:int) -> Queue(T) {
    if capacity<=0 || capacity>max(int)/size_of(Job(T,true)) {panic("invalid worker queue capacity")}
    context.allocator=runtime.heap_allocator()
    ring,err:=new(Ring(T))
    if err!=nil {panic("cannot allocate queue")}
    ring.entries,err=make([]Job(T,true),capacity)
    if err!=nil {free(ring);panic("cannot allocate queue entries")}
    return {ring}
}

submit :: proc(q:Queue($T),data:T,action:proc(T)) {
    r:=q.ring
    if r.used==len(r.entries) {panic("worker queue full")}
    slot:=(r.head+r.used)%len(r.entries)
    r.entries[slot]=launch(data,action,true)
    r.used+=1
}

receive :: proc(q:Queue($T)) -> T {
    r:=q.ring
    if r.used==0 {panic("worker queue empty")}
    job:=r.entries[r.head]
    r.entries[r.head]={}
    r.head=(r.head+1)%len(r.entries)
    r.used-=1
    return finish(job)
}

close :: proc(q:Queue($T)) {
    context.allocator=runtime.heap_allocator()
    if q.ring.used!=0 {panic("receive pending worker results before close")}
    delete(q.ring.entries)
    free(q.ring)
}
