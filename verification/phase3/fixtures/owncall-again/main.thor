package main
import "core:fmt"
import "core:slice"
make_copy :: proc(xs: []int) -> []int { return slice.clone(xs[1:]) }
again :: proc(xs: []int, n: int) -> []int {
    if n == 0 { return make_copy(xs) }
    return again(xs, n-1)
}
main :: proc() {
    xs :> []int{2, 3, 4}
    a ~:= again(xs, 3)
    a[0] += 7
    fmt.println(a, xs)
}
