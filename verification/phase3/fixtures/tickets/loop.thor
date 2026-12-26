package main
import "core:fmt"
import s "thor:shared"
main :: proc() {
    owner := s.create(17)
    defer s.release(owner)
    d := make([]int, 1)
    defer delete(d)
    i := 0
    for i < 2 {
        first := s.try_read(owner)
        other := s.try_read(owner)
        defer s.release(other)
        defer s.release(first)
        writing := s.try_write(owner)
        if !s.valid(writing) {
            observed := s.get(first)
            d[0] = observed
        }
        s.release(writing)
        i = i + 1
    }
    writer := s.try_write(owner)
    if s.valid(writer) {
        defer s.release(writer)
        v := d[0]
        s.set(writer, v)
        fmt.println(s.get(writer))
        return
    }
    fmt.println(0)
}
