package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {3, 4}}
    a := rows
    x := a[0]
    x[1] = 9
    fmt.println(rows[0][1])
}
