package main
import "core:fmt"

main :: proc() {
    rows := make([][]int, 1)
    rows[0] = make([]int, 1)
    row := rows[0]
    delete(rows)
    row[0] = 9
    fmt.println(row[0])
    delete(row)
}
