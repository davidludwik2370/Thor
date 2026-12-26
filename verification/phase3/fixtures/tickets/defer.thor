package main
import "core:fmt"
import "thor:shared"
main :: proc() {
    x := shared.create(23)
    defer shared.release(x)
    a := shared.try_read(x)
    b := shared.try_read(x)
    if true {
        r := a
        defer shared.release(r)
        r = b
    }
    fmt.println(shared.valid(a))
    fmt.println(shared.valid(b))
    shared.release(a)
    shared.release(b)
}
