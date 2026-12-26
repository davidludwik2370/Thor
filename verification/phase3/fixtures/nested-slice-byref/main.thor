package main
import "core:fmt"

main :: proc() {
    rows := make([][]int, 2)
    defer delete(rows)
    for &row in rows { row = make([]int, 1) }
    for row in rows { fmt.println(len(row))
    delete(row) }
}
