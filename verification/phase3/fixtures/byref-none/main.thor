package main
import "core:fmt"
form :: proc(xs: []int) -> int { return len(xs) }
main :: proc() {
    fmt.println(form([]int{}))
}
