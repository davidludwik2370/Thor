package main
import "core:fmt"

@(contract={.read(xs), .write(ys)})
shift :: proc(xs, ys: []int) { ys[1] = xs[0] }

main :: proc() {
    a ~:= make([]int, 2)
    a[0] = 45
    shift(a, a)
    fmt.println(a[1])
}
