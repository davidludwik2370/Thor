package main
import "core:fmt"
at :: proc(xs: [2]int, i: int) -> (int, bool) {
    if i < 0 || i >= len(xs) { return 0, false }
    return xs[i], true
}
main :: proc() {
    for k in 1..=2 {
        y := at([4, 6], k) or_else 9
        fmt.println(y)
    }
}
