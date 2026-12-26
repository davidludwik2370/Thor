package main
import "core:fmt"
bump :: proc(xs: []int) -> int { xs[1] = 8; fmt.println(xs[1]); return 8 }
main :: proc() {
    a := [1, 3]
    fmt.println(bump(a[:]) in a)
    fmt.println(a[1])
}
