package main
import "core:fmt"
import "core:slice"
seed :: proc() -> []int { return make([]int, 2) }
duplicate :: proc(input: []int) -> []int { return slice.clone(input) }
main :: proc() {
    a ~:= seed()
    a[0] = 17
    b ~:= duplicate(a)
    a[0] += 1
    fmt.println(a, b)
}
