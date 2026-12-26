package main
import "core:fmt"
choose :: proc(xs: []int) -> (v: int, ok: bool) {
    defer fmt.println(10)
    v = min(..xs) or_return
    return v,true
}
main :: proc() {
    a: []int
    b := []int{3, 4}
    x, ok := choose(a)
    fmt.println(x, ok)
    x, ok = choose(b)
    fmt.println(x, ok)
}
