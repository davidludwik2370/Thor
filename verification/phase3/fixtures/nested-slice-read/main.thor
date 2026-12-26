package main
import "core:fmt"

at :: proc(a: [][]int) -> int { return a[-1][0] }

main :: proc() {
    rows := [][]int{{1, 2}, {}, {2, 3}}
    fmt.println(at(rows))
}
