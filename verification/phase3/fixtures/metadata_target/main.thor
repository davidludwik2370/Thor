package main
import "core:fmt"
Callback :: #type proc(x, y: int, text :> #caller_expression(y)) -> string
pick :: proc(one, two: int, s :> #caller_expression(two)) -> string { return s }
main :: proc() {
    f: Callback = pick
    fmt.println(f(1+2,(3+4)*5))
    fmt.println(pick(4,-6*2))
}
