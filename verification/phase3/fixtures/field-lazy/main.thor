package main
import "core:fmt"
side :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    if false { fmt.println(f"skip {side(3)}") }
    fmt.println(f"{side(7):04d} {side(9)}")
}
