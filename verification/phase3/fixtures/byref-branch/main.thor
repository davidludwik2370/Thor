package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
apply :: proc(p: ^int, v: int) { if v < 4 { bump(p, 4) } else { p^ = v } }
main :: proc() {
    a := 1
    b := 4
    apply(&a, 3)
    apply(&b, 10)
    fmt.println(a, b)
}
