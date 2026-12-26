package main
import "core:fmt"
@(no_alloc) output :: proc(s: []int) { fmt.println(s) }
main :: proc() {
    output([]int{3,4})
}
