package main
import "core:fmt"
next :: proc(n: int) -> int { fmt.println(n); return n }
main :: proc() {
    a ~:= make([dynamic]int, next(1),next(3))
    n := append(&a, next(2), next(3))
    fmt.println(a, n, cap(a))
}
