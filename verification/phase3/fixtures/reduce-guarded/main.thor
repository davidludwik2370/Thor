package main
import "core:fmt"
mark :: proc(n: ^int, v: int) -> int {
    n^ = n^*10 + v
    return v
}
main :: proc() {
    n := 0
    a := []int{3}
    b := true || max(mark(&n, 7), ..a) == 7
    fmt.println(b, n)
}
