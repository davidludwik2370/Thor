package main
import "core:fmt"
@(contract={.drain(rows)})
clear :: proc(rows: [][]int) {
    for row in rows { delete(row) }
}
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    ys := make([][]int, 3)
    for i in 0..<len(ys) { ys[i] = make([]int, 1) }
    clear(xs)
    clear(ys)
    fmt.println(len(ys))
    delete(ys)
    fmt.println(len(xs))
    delete(xs)
}
