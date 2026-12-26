package main
import "core:fmt"
import s "thor:shared"
main :: proc() {
    a := s.create(true)
    weak := s.downgrade(a)
    defer s.release(weak)
    b := s.create_child(a)
    c := s.create_child(b)
    s.release(a)
    s.release(b)
    r := s.try_read(c)
    s.release(c)
    d := s.child(r)
    s.release(r)
    e := s.try_write(d)
    f := s.child(e)
    s.release(d)
    s.release(e)
    w := s.try_write(f)
    s.set(w, false)
    s.release(w)
    g := s.try_read(f)
    s.release(f)
    if s.valid(g) {
        fmt.println(s.get(g))
    }
    s.release(g)
    h := s.upgrade(weak)
    fmt.println(s.valid(h))
    s.release(h)
}
