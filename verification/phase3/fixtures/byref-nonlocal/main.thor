package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
noisy :: proc() { fmt.println(35) }
calc :: fn(n: int) -> int { y := n; bump(&y,1); return y }
main :: proc() {
    x := 1
    noisy()
    fmt.println(calc(x))
}
