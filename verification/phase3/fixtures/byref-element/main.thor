package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
main :: proc() {
    xs := [3]int{5, 8, 7}
    bump(&xs[-1], 6)
    fmt.println(xs)
}
