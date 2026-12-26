package main
import w "thor:workers"
import "core:fmt"

bump :: proc(xs: []int) {
    for i in 0..<len(xs) { xs[i] = xs[i] + 1 }
}

main :: proc() {
    a := make([]int, 5)
    j := w.split_write(a, 5, bump)
    w.wait(j)
    k := w.write_range(a, 5, 5, bump)
    w.wait(k)
    fmt.println(a[4])
    delete(a)
}
