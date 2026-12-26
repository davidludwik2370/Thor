package main
import "core:fmt"
bounds :: fn(a, b: int) -> (lo, hi: int) {
    lo = a
    hi = b
    return
}
main :: proc() {
    n := 3
    first,last := bounds(n, n+2)
    fmt.println(first,last)
}
