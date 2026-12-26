package main
import "core:fmt"
count :: proc(xs: []int) -> int {
    fmt.println(len(xs))
    return len(xs)
}
main :: proc() {
    xs :> []int{4, 5, 6}
    ys := make([]int, count(xs[1:]))
    defer delete(ys)
    fmt.println(ys)
    copy(ys, xs)
    fmt.println(ys)
}
