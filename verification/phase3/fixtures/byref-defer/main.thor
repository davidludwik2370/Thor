package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
forward :: proc(p: ^int) { defer bump(p, 5); p^ *= 4 }
main :: proc() {
    x := 2
    forward(&x)
    fmt.println(x)
}
