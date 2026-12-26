package main
import "core:fmt"
form :: proc(xs, ys: []int) -> int { xs[0] = 8; return xs[0]+ys[0] }
main :: proc() {
    fmt.println(form([]int{3},[]int{4}))
}
