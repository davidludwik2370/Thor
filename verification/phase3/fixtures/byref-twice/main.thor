package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
main :: proc() {
    x := 2
    bump(&x, 2)
    bump(n=x, dst=&x)
    fmt.println(x)
}
