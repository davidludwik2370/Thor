package main
import "core:fmt"
set :: proc(dst: ^int) { dst^ = 7 }
use_local :: fn(n: int) -> int { y: int; set(&y); return y+n }
main :: proc() {
    x := 4
    fmt.println(use_local(x))
}
