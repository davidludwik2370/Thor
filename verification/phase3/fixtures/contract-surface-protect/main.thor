package main
import "core:fmt"

@(contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }

main :: proc() {
    a ~:= make([]int, 2)
    b :> a[1:]
    fmt.println(at(b))
}
