package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
forward :: proc(p: ^int) { bump(&p^, 4) }
main :: proc() {
    x := 8
    forward(&x)
    fmt.println(x)
}
