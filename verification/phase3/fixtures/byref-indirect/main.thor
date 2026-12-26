package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
forward :: proc(p: ^int) { bump(p, p^) }
calc :: fn(n: int) -> int { y := n; forward(&y); return y }
main :: proc() {
    n := 6
    fmt.println(calc(n))
}
