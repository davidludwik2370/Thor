package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
main :: proc() {
    x := 8
    p := &x
    q := p
    bump(q, 1)
    fmt.println(p^, x)
}
