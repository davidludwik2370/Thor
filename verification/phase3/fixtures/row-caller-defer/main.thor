package main
import "core:fmt"
@(contract={.drain(rows)})
clear :: proc(rows: [][]int) {
    for row in rows { defer delete(row) }
}
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    clear(xs)
    fmt.println(len(xs))
    delete(xs)
}
