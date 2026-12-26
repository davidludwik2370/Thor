package main
import "core:fmt"
mark :: proc(n: ^int, v: int) -> int {
    n^ = n^*10 + v
    return v
}
main :: proc() {
    n := 0
    a := []int{7}
    b: []int
    x := min(..a) or_else mark(&n, 1)
    y := max(..b) or_else mark(&n, 2)
    fmt.println(x, y, n)
}
