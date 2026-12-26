package main
import "core:fmt"

@(contract={.return_owned(saved), .read(xs), .return_view(part, xs)})
split :: proc(xs: []int, left: bool) -> (part: []int, saved: []int) {
    saved = make([]int, 2)
    if left {
        part = xs[:1]
        return
    }
    part = xs[1:]
    return
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    a[0] = 23
    p, s := split(a, false)
    q, t := split(a, true)
    fmt.println(q[0])
    delete(t)
    s[1] = 47
    fmt.println(p[0])
    delete(a)
    fmt.println(s[1])
    delete(s)
}
