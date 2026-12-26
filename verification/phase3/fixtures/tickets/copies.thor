package main
import "core:fmt"
import "thor:shared"
main :: proc() {
    x := make([]int, 1)
    defer delete(x)
    x[0] = 5
    a := shared.create_copy(&x)
    defer shared.release(a)
    r := shared.try_read(a)
    before := shared.copy_slice(r)
    defer delete(before)
    shared.release(r)
    w := shared.try_write(a)
    x[0] = 31
    shared.replace_copy(w, &x)
    x[0] = 0
    after := shared.copy_slice(w)
    shared.release(w)
    defer delete(after)
    i := before[0]
    j := after[0]
    fmt.println(i)
    fmt.println(j)
}
