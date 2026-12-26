package main
import "core:fmt"
import "thor:basic"
main :: proc() {
    context.allocator = basic.scoped_arena()
    a := make([]int, 1)
    a[0] = 2
    b := a[:]
    i := 0
    for i < 3 {
        context.allocator = basic.scoped_arena()
        c := make([]int, 1)
        c[0] = i + 1
        d := c[0]
        x := b[0]
        b[0] = x + d
        i = i + 1
    }
    if i == 3 {
        context.allocator = basic.scoped_arena()
        s := make([]int, 1)
        e := b[0]
        s[0] = e + 2
        v := s[0]
        fmt.println(v)
        return
    }
    fmt.println(i)
}
