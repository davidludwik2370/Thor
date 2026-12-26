package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {}, {2, 3}}
    for row, i in rows { fmt.println(i, len(row)) }
}
