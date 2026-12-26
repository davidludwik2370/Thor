package main
import "core:fmt"
main :: proc() {
    xs := make([][]int, 2)
    for i in 0..<len(xs) { xs[i] = make([]int, 1) }
    clear(xs)
    fmt.println(len(xs))
    delete(xs)
}
