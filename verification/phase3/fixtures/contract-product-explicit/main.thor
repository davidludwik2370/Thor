package main
import "core:fmt"

@(contract={.return_owned(saved), .read(xs), .return_view(part, xs)})
split :: proc(xs: []int) -> (part: []int, saved: []int) {
    defer fmt.println(len(part))
    defer fmt.println(len(saved))
    return xs[1:], make([]int, 4)
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    p, s := split(a)
    s[1] = 47
    fmt.println(p[0])
    delete(a)
    fmt.println(s[1])
    delete(s)
}
