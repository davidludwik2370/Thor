package main
import "core:fmt"

@(contract={.return_owned(saved), .read(xs), .return_view(part, xs)})
split :: proc(xs: []int) -> (part: []int, saved: []int) {
    return xs[1:], make([]int, 2)
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    p, s := split(a)
    s[1] = 47
    fmt.println(p[0])
    q, t := split(s)
    delete(a)
    fmt.println(q[0])
    delete(s)
    t[0] = 59
    fmt.println(t[0])
    delete(t)
}
