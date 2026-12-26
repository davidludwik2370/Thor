package main
import "core:fmt"

forward :: proc(xs: []int) -> (n: int, ok: bool) {
    defer fmt.println(7)
    n = min(..xs) or_return
    fmt.println(8)
    return n, true
}

main :: proc() {
    xs := [5, 2, 9]
    a, ok := forward(xs[:])
    b, found := forward(nil)
    fmt.println(a, ok, b, found)
}
