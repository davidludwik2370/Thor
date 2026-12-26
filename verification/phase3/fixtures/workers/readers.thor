package main
import w "thor:workers"
import "core:fmt"

peek :: proc(xs: []int) {
    for i in 0..<len(xs) { _ = xs[i] }
}

main :: proc() {
    a := make([]int, 5)
    defer delete(a)
    one := w.read(a, peek)
    two := w.read(a, peek)
    defer w.wait(one)
    w.wait(two)
    fmt.println(a[4])
}
