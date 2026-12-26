package main
import "core:fmt"
import "thor:shared"
main :: proc() {
    a := shared.create(6)
    r := shared.try_read(a)
    t := r
    shared.release(r)
    shared.release(a)
    b := shared.create(12)
    n := shared.try_read(b)
    shared.release(b)
    shared.release(n)
    fmt.println(shared.get(t))
}
