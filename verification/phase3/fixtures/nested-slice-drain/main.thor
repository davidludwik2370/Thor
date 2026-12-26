package main
import "core:fmt"

main :: proc() {
    rows := make([][]int, 2)
    defer delete(rows)
    for i in 0..<len(rows) { rows[i] = make([]int, i+1) }
    for row in rows { fmt.println(len(row))
    delete(row) }
}
