package main
import "core:fmt"
swap :: fn(xs: []int) -> int {
    xs[0], xs[1] = xs[1], xs[0]
    return xs[0]
}
main :: proc() {
    a ~:= make([]int, 2)
    fmt.println(swap(a))
}
