package main
import "core:fmt"
max :: proc(a, b: int) -> int { return a - b }
main :: proc() {
    fmt.println(max(5, 8), min(3, 8))
}
