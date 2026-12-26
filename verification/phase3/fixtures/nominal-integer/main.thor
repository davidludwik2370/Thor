package main
import "core:fmt"
A :: distinct int
B :: distinct int
main :: proc() {
    x := A(5)
    y := B(8)
    fmt.println(A(y) - x)
}
