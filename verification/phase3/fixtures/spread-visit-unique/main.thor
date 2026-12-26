package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    flat_unique := set[int]{..row for row in rows}
    defer delete(flat_unique)
    fmt.println(len(flat_unique))
}
