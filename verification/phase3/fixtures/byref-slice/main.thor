package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
main :: proc() {
    xs := []int{5, 8, 7}
    bump(&xs[0], 4)
    fmt.println(xs)
}
