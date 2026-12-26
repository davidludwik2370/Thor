package main
import "core:fmt"
@(contract={.drain(rows)})
clear :: proc(rows: [][]int) {
    for row in rows { delete(row) }
}
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    if true {
        clear(xs)
    } else {
        for item in xs { delete(item) }
    }
    fmt.println(len(xs))
    delete(xs)
}
