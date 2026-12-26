package main
import "core:fmt"
append :: proc(n: int) -> int { return n + 7 }
main :: proc() {
    n := append(3)
    fmt.println(n)
}
