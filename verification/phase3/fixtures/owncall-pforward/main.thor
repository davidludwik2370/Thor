package main
import "core:fmt"
import "core:slice"
copy_tail :: fn(xs: []int) -> []int { return slice.clone(xs[1:]) }
make_copy :: fn(xs: []int) -> []int { copy_tail(xs) }
main :: proc() {
    xs :> []int{2, 3, 4}
    a ~:= make_copy(xs)
    a[0] += 7
    fmt.println(a, xs)
}
