package main
import "core:fmt"
tick :: proc(n: int) -> int { fmt.println(n); return n }
order :: proc(a: int, b: int, c: int = 0) -> int {
    return 100*a + 10*b + c
}
main :: proc() {
    fmt.println(order(c=tick(3), b=tick(2), a=tick(1)))
    fmt.println(order(b=tick(5), a=tick(4)))
    fmt.println(order(tick(7), tick(8)))
}
