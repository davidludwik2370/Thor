package main
import "core:fmt"
import "thor:basic"
main :: proc() {
    context.allocator = basic.scoped_arena()
    a := make([]int, 1)
    b := a[:]
    if true {
        context.allocator = basic.scoped_arena()
        c := make([]int, 1)
        b = c[:]
    }
    v := b[0]
    fmt.println(v)
}
