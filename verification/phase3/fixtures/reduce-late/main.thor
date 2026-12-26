package main
import "core:fmt"
change :: proc(xs: []int) -> int { xs[0] = 90; return -2 }
main :: proc() {
    a := [2]int{1, 3}
    first := max(**a, change(a[:]))
    a[0] = 1
    x, ok := max(**a, change(a[:]), ..a[:])
    fmt.println(first, x,ok)
}
