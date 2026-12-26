package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {3, 4}}
    part := rows[1:]
    part[0][0] += 3
    fmt.println(rows[1][0])
}
