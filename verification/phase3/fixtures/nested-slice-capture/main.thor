package main
import "core:fmt"

show :: proc(x: int) -> int { fmt.println(x); return x }

main :: proc() {
    rows := [][]int{{show(4)}, {show(3), show(2)}}
    fmt.println(rows[show(1)][show(0)])
}
