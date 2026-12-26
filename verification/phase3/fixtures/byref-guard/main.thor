package main
import "core:fmt"
step :: proc(p: ^int, v: int) { if v == 0 { return }; defer p^ += 1; p^ += v }
calc :: fn(n: int) -> int { y := n; step(&y,n); return y }
main :: proc() {
    n := 4
    fmt.println(calc(n),calc(0))
}
