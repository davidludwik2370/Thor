package main
import w "thor:workers"
import "core:fmt"

bump :: proc(xs: []int) {
    for i in 0..<len(xs) { xs[i] = xs[i] + 1 }
}

main :: proc() {
    a := make([]int, 5)
    w.partition(a, 3, bump)
    left := w.write_range(a, 0, 2, bump)
    right := w.write_range(a, 2, 5, bump)
    w.wait(right)
    w.wait(left)
    fmt.println(a[0])
    fmt.println(a[4])
    delete(a)
}
