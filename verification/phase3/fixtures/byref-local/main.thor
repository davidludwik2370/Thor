package main
import "core:fmt"
set :: proc(dst: ^int) { dst^ = 7 }
main :: proc() {
    y: int
    set(&y)
    fmt.println(y)
}
