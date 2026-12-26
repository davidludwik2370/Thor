package main
import "core:fmt"

row :: fn(k: int) -> [2]int {
    [k, k + 1]
}

show :: proc(rows: [2][2]int) {
    fmt.println(rows)
    fmt.println(rows[-1][0])
}

main :: proc() {
    a := [10, 20, 30]
    fmt.println(a)
    show([row(1), [3, 4]])
    show([2][2]int{{5, 6}, {7, 8}})
    b: [2]f32 > [1, 0.25]
    fmt.println(b)
    fmt.println([?]bool{true, false})
    fmt.println([2]int{})
    empty: [0]int = []
    fmt.println(empty)
}
