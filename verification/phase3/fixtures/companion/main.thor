package main
import "core:fmt"

main :: proc() {
    row ~:= make([]int, 3)
    i := len(row) - 4
    row[i] = 42
    fmt.println(fetch(row, count(row) - 1))
}
