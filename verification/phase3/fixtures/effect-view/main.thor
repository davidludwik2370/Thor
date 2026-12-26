package main
import "core:fmt"
@(no_alloc) tail :: proc(a: []int) -> []int { return a[1:] }
main :: proc() {
    x := [5,6]
    fmt.println(tail(x[:]))
}
