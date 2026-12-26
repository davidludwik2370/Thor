package main
import "core:fmt"

@(contract={.write(left), .write(right), .take(a), .take(b), .owns(left, a), .owns(right, b)})
install :: proc(left: ^[]int, b: []int, a: []int, right: ^[]int) {
    right^ = b
    left^ = a
}

@(contract={.write(xs), .write(ys)})
swap_first :: proc(xs, ys: []int) {
    temp := xs[0]
    xs[0] = ys[0]
    ys[0] = temp
}

main :: proc() {
    a := make([]int, 1)
    b := make([]int, 1)
    a[0] = 12
    b[0] = 39
    x: []int
    y: []int
    install(&x, b, a, &y)
    defer delete(x)
    defer delete(y)
    swap_first(x, y)
    fmt.println(x[0])
    fmt.println(y[0])
}
