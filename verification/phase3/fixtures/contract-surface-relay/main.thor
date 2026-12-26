package main
import "core:fmt"

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int { return xs[1:] }
forward :: proc(v: []int) -> []int { return tail(v) }

main :: proc() {
    a ~:= make([]int, 4)
    b := forward(a)
    fmt.println(len(b))
}
