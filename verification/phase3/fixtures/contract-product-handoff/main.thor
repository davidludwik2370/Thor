package main
import "core:fmt"

@(contract={.return_owned(saved), .take(data), .read(xs), .return_view(part, xs)})
split :: proc(xs: []int, data: []int) -> (part: []int, saved: []int) {
    return xs[1:], data
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    b := make([]int, 2)
    p, s := split(a, b)
    s[1] = 47
    fmt.println(p[0])
    delete(a)
    fmt.println(s[1])
    delete(s)
}
