package main
import "core:fmt"
first :: proc(xs: []int) -> int { return xs[0] }
start :: fn(xs: []int) -> int { return first(xs) }
main :: proc() {
    v := []int{5, 6}
    fmt.println(start(v))
}
