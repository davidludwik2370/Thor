package main
import "core:fmt"
import "core:slice"
make_copy :: proc(xs: []int) -> []int {
    if len(xs) == 0 { return make([]int, 1) }
    return slice.clone(xs)
}
main :: proc() {
    xs :> []int{2, 3, 4}
    a ~:= make_copy(xs)
    a[0] += 7
    fmt.println(a, xs)
}
