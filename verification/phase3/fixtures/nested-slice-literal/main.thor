package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {}, {2, 3}}
    fmt.println(len(rows))
    fmt.println(rows[0][1])
    fmt.println(len(rows[1]))
}
