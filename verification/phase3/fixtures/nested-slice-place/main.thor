package main
import "core:fmt"

show :: proc(x: int) -> int { fmt.println(x); return x }

main :: proc() {
    rows := [][]int{{1, 2}, {3, 4}}
    rows[show(0)] = rows[show(1)]
    fmt.println(rows[0][0])
}
