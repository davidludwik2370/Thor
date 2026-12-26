package main
import "core:fmt"
@(no_alloc) run :: proc(x:int) -> int { y := x; { y += 2 }; return y }
main :: proc() {
    x ~:= make([]int,3)
    fmt.println(run(len(x)))
}
