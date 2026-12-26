package main
import "core:fmt"

@(contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }
@(contract={.write(xs)})
put :: proc(xs: []int, x: int) { xs[0] = x }

main :: proc() {
    a ~:= make([]int, 2)
    put(a, 10)
    put(a, at(a) + 7)
    fmt.println(at(a))
}
