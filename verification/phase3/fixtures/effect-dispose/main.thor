package main
import "core:fmt"
drain :: proc(x: []int) { defer delete(x) }
main :: proc() {
    x := make([]int,2)
    drain(x)
    fmt.println(1)
}
