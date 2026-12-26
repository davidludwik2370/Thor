package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {3, 4}}
    old := rows[0]
    rows[0] = rows[1]
    old[0] = 9
    fmt.println(old[0])
    fmt.println(rows[0][0])
}
