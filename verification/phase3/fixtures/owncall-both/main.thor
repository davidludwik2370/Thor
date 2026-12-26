package main
import "core:fmt"
import "core:slice"
make_copy :: fn(xs: []int) -> []int {
    own := slice.clone(xs)
    own[1] = 11
    if len(own) > 0 { return own }
    return own
}
main :: proc() {
    xs :> []int{2, 3, 4}
    a ~:= make_copy(xs=xs)
    a[0] += 7
    fmt.println(a, xs)
}
