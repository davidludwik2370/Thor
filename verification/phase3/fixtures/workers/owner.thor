package main
import w "thor:workers"
import "core:fmt"

bump :: proc(xs: []int) {
    for i in 0..<len(xs) { xs[i] = xs[i] + 1 }
}

main :: proc() {
    a := make([]int, 5)
    left := w.split_write(a, 0, bump)
    w.wait(left)
    send := w.spawn(a, bump)
    b := w.join(send)
    next := w.write(b, bump)
    w.wait(next)
    fmt.println(b[3])
    delete(b)
}
