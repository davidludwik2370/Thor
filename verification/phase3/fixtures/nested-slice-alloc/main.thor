package main
import "core:fmt"

main :: proc() {
    rows := make([][]int, 2)
    defer delete(rows)
    rows[0] = make([]int, 3)
    defer delete(rows[0])
    rows[0][0] = 5
    fmt.println(len(rows[1]))
    fmt.println(rows[0][0])
}
