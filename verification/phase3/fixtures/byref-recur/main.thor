package main
import "core:fmt"
step :: proc(p: ^int, n: int) { if n > 0 { p^ += 1; step(p, n-1) } }
calc :: fn(n: int) -> int { k := 0; step(&k,n); return k }
main :: proc() {
    x := 5
    fmt.println(calc(x))
}
