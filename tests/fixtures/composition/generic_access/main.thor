package main
import "core:fmt"
head :: proc(#ro xs: $S/[]$T) -> T { return xs[0] }
replace :: proc(#mut xs: $S/[]$T, x: T) { xs[0] = x }
first :: proc(#ro xs: ..int) -> int { return xs[0] }
main :: proc() {
    src :> []int{3, 4}
    dst := []int{1, 2}
    a: int > head(src)
    replace(dst, a)
    b := first(5, 6)
    left, right: int > a, b
    fmt.println(left, dst, right)
}
