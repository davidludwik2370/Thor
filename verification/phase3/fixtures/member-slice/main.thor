package main
import "core:fmt"
has :: proc(x: int, ns: []int) -> bool { return x in ns }
main :: proc() {
    a := [4, 8, 15, 16]
    view := a[1:3]
    fmt.println(has(4, view))
    fmt.println(8 in view)
    a[1] = 2
    fmt.println(8 not_in view)
    fmt.println(has(2, a[:]))
    fmt.println(4 in a[:0])
    fmt.println(true in [false, true])
}
