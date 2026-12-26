package main
import "core:fmt"

@(contract={.read(a), .read(b), .return_view(a, b)})
choose :: proc(a, b: []int, left: bool) -> []int {
    if left { return a }
    return b
}

@(contract={.exclusive(xs)})
step :: proc(xs: []int) { xs[0] = xs[0] + 1 }

relay :: proc(x, y: []int, b: bool) -> []int { return choose(y, x, b) }
main :: proc() {
    a ~:= make([]int, 2)
    b ~:= make([]int, 3)
    part :> relay(b, a, len(a) > len(b))
    fmt.println(part[0])
    step(b)
    fmt.println(b[0])
}
