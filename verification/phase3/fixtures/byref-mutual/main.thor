package main
import "core:fmt"
a :: proc(p: ^int, n: int) { if n > 0 { p^ += 1; b(p,n-1) } }
b :: proc(p: ^int, n: int) { if n > 0 { p^ += 2; a(p,n-1) } }
calc :: fn(n: int) -> int { x := 0; a(&x,n); return x }
main :: proc() {
    x := 4
    fmt.println(calc(x))
}
