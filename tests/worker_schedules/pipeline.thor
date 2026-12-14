package main
import w "thor:workers"

Box :: struct($T:typeid) { data: []T }
Packet :: struct { left:Box(int), right:[]int, stop:bool }
bump :: proc(a:[]int) {
    for i in 0..<len(a) { a[i] += 1 }
}
outer :: proc(p:Packet) {
    a:=p.left.data
    job:=w.write(a,bump)
    defer w.wait(job)
    if p.stop { return }
    w.partition(p.right, 2, bump)
}

work :: proc(stop:bool) {
    q:=w.queue(Packet, 1)
    a:=make([]int,2)
    b:=make([]int,3)
    p:=Packet{Box(int){a}, b, stop}
    w.submit(q,p,outer)
    result:=w.receive(q)
    w.close(q)
    ch:=w.message(Packet)
    r:=w.listen(ch,outer)
    w.send(ch,result)
    done:=w.join(r)
    defer delete(done.left.data)
    defer delete(done.right)
    if done.left.data[1]!=2 {panic("wrong count")}
    if stop {
        if done.right[0]!=0 {panic("early exit")}
        return
    }
    if done.right[2]!=2 {panic("lost packet")}
}
main :: proc() {work(false);work(true)}
