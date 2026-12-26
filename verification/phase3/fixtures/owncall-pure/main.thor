package main
import "core:fmt"
import "core:slice"
make_copy :: fn(xs: []int) -> []int { slice.clone(xs[1:]) }
main :: proc() {
    xs :> []int{2, 3, 4}
    a ~:= make_copy(xs)
    a[0] += 7
    fmt.println(a, xs)
}
