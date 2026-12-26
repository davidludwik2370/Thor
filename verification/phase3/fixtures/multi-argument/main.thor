package main
import "core:fmt"

pair :: proc(xs: [2]int) -> (int, int) { return xs[0], xs[1] }

main :: proc() {
    x, y := pair([6, 7])
    fmt.println(x * y)
}
