package main
import "core:fmt"
Pair :: struct { left, right: int }
set :: proc(dst: ^int) { dst^ = 7 }
main :: proc() {
    p := Pair{2, 3}
    set(&p.left)
    fmt.println(p.left, p.right)
}
