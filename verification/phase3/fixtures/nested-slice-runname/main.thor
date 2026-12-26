package main
import "core:fmt"

@(contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }

main :: proc() {
    a ~:= make([]int, 1)
    a[0] = 17
    run := at(a)
    fmt.println(run)
}
