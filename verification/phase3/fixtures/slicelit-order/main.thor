package main
import "core:fmt"
mark :: proc(x: int) -> int {
    fmt.println(x)
    return x + 10
}
main :: proc() {
    values := []int{mark(1), mark(2), mark(3)}
    fmt.println(values)
}
