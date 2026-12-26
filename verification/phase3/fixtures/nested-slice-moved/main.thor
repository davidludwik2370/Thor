package main
import "core:fmt"

main :: proc() {
    rows := make([][]int, 2)
    defer delete(rows)
    rows[0] = make([]int, 1)
    rows[1] = make([]int, 2)
    saved := rows[0]
    rows[0] = rows[1]
    delete(saved)
    fmt.println(len(rows[0]))
    delete(rows[0])
}
