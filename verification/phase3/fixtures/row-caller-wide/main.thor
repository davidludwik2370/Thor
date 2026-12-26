package main
import "core:fmt"
@(contract={.drain(rows)})
clear :: proc(rows: [][]int) {
    for row in rows { delete(row) }
}
main :: proc() {
    xs := make([][]int, 5)
    for i in 0..<len(xs) { xs[i] = make([]int, 4) }
    clear(xs)
    fmt.println(len(xs))
    delete(xs)
}
