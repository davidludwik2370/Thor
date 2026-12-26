package main
import "core:fmt"

@(contract={.write(xs)})
put :: proc(xs: []int, x: int) { xs[0] = x }
@(contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }

main :: proc() {
    a ~:= make([]int, 1)
    put(a, 6)
    fmt.println(at(a))
}
