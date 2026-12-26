package main
import "core:fmt"
mark :: proc(n: ^int, v: int) -> int {
    n^ = n^*10 + v
    return v
}
main :: proc() {
    n := 0
    a := []int{7}
    fmt.println(type_of(min(mark(&n, 1), ..a)) == int, n)
}
