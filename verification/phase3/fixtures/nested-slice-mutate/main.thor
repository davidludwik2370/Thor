package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {3, 4}}
    for row, i in rows { if i == 0 { rows[1] = row }
    fmt.println(row[0]) }
}
