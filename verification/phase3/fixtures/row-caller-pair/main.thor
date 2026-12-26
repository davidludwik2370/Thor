package main
import "core:fmt"
@(contract={.drain(first), .drain(other)})
dispose :: proc(first: [][]int, other: [][]int) {
    for elem in other { delete(elem) }
    for elem in first { defer delete(elem) }
}
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    ys := make([][]int, 3)
    for i in 0..<len(ys) { ys[i] = make([]int, 1) }
    dispose(xs, ys)
    fmt.println(len(ys))
    delete(xs)
    delete(ys)
}
