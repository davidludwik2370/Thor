package main
import "core:fmt"

@(unused, contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }

main :: proc() {
    fmt.println(9)
}
