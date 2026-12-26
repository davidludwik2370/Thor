package main
import "core:fmt"
@(no_alloc) run :: proc(a: []int) { defer a[0] = 2; a[0] = 3 }
main :: proc() {
    x := [5,6]
    run(x[:])
    fmt.println(x)
}
