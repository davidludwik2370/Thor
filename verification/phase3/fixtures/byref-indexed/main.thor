package main
import "core:fmt"
bump :: proc(dst: ^int, n: int) { dst^ += n }
at :: proc() -> int { fmt.println("once"); return 1 }
main :: proc() {
    xs := [3]int{5, 8, 7}
    bump(&xs[at()], 5)
    fmt.println(xs)
}
