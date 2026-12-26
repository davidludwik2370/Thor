package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1, 2}, {}, {2, 3}}
    counts := [len(row) for row in rows]
    defer delete(counts)
    fmt.println(counts)
}
