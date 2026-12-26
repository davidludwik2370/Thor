package main
import "core:fmt"
import "core:slice"
make_copy :: proc(xs: []int) -> []int { return slice.clone(xs[1:]) }
main :: proc() {
    xs :> []int{2, 3, 4}
    a := make_copy(xs)
    defer delete(a)
    a[0] += 7
    fmt.println(a, xs)
}
