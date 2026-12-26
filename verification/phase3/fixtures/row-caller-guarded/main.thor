package main
import "core:fmt"
@(contract={.drain(rows)})
clear :: proc(rows: [][]int, early: bool) {
    if early {
        for v in rows { delete(v) }
        return
    }
    for row in rows { delete(row) }
}
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    clear(xs, true)
    fmt.println(len(xs))
    delete(xs)
}
