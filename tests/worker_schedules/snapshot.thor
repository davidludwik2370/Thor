package main
import w "thor:workers"
import snap "thor:worker_copy"
Data :: struct {rows:[]int}
inc :: proc(xs:[]int){for i in 0..<len(xs) {xs[i]+=1}}
update :: proc(c:w.Shared(^Data)) {
    wr:=w.lock(c)
    defer w.unlock(wr)
    p:=snap.snapshot(wr)
    defer snap.free_snapshot(p)
    task:=w.write(p.rows,inc)
    w.wait(task)
    snap.replace_copy(wr,p)
}
main :: proc(){
    a:=Data{make([]int, 7)}
    c:=snap.cell_copy(&a)
    delete(a.rows)
    weak:=w.downgrade(c)
    j:=w.start_cell(c,update)
    k:=w.start_cell(c,update)
    w.wait(k)
    w.wait(j)
    g:=w.read_lock(c)
    w.release(c)
    q:=snap.snapshot(g)
    w.unlock(g)
    last:=w.upgrade(weak)
    if w.valid(last) {panic("revived")}
    w.release(last)
    w.release(weak)
    if q.rows[6]!=2 {panic("lost update")}
    snap.free_snapshot(q)
}
