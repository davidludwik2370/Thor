package main
import "core:fmt"
form :: proc(xs: []int) -> int { xs[0] += 1; return xs[0] }
main :: proc() {
    fmt.println(form([]int{3,4}),form([]int{7}))
}
