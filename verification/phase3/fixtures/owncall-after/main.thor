package main
import "core:fmt"
import "core:slice"
make_copy :: proc(xs: []int) -> []int { return slice.clone(xs) if len(xs) > 0 else make([]int,1) }
main :: proc() {
    xs :> []int{}
    a ~:= make_copy(xs)
    a[0] += 7
    fmt.println(a, xs)
}
