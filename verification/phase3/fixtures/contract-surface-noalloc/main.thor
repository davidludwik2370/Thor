package main
import "core:fmt"

@(no_alloc, contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }

main :: proc() {
    a ~:= make([]int, 1)
    fmt.println(at(a))
}
