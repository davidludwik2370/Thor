package main
import "core:fmt"

@(contract={.read(right), .read(left), .return_view(left, right)})
pick :: proc(left: []int, use_left: bool, right: []int) -> []int {
    if use_left { return left[1:] }
    return right
}

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int { return xs[1:] }

main :: proc() {
    a := make([]int, 3)
    b := make([]int, 2)
    a[2] = 31
    b[1] = 47
    left := pick(a, true, b)
    l := tail(left)
    fmt.println(l[0])
    right := pick(a, false, b)
    r := tail(right)
    fmt.println(r[0])
    delete(b)
    delete(a)
}
