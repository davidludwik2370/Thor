package main
import "core:fmt"
edit :: proc(xs: []int, x: int) -> int { xs[2] = 7; return x }
main :: proc() {
    xs := [1, 2, 3]
    ys ~:= [edit(xs[:], x) for x in xs]
    xs[0] = 44
    ys[1] += 3
    fmt.println(ys[0], ys[1], ys[2], xs[1])
}
