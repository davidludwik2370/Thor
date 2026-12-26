package main
import "core:fmt"
drain :: proc(x: []int) { delete(x) }
main :: proc() {
    x := make([]int,2)
    drain(x)
    fmt.println(1)
}
