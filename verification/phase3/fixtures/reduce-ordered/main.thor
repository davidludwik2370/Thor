package main
import "core:fmt"
mark :: proc(n: ^int, v: int) -> int {
    n^ = n^*10 + v
    return v
}
supply :: proc(n: ^int, xs: []int) -> []int {
    n^ = n^*10 + 4
    return xs
}
main :: proc() {
    n := 0
    xs := []int{8, 9}
    v, ok := max(mark(&n, 1), **[2]int{mark(&n, 2), mark(&n, 3)}, ..supply(&n, xs))
    fmt.println(v, ok, n)
}
