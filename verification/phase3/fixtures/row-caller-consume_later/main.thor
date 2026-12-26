package main
import "core:fmt"
@(contract={.consume(rows)})
clear :: proc(rows: [][]int) {
    defer delete(rows)
    for row in rows { delete(row) }
}
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    fmt.println(len(xs))
    clear(xs)
}
