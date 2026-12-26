package main
import "core:fmt"
outer :: proc($N:int) -> int { first :: proc(x:int) -> int {return next(x)+N}; next :: proc(y:int) -> int {return y+1}; return first(N) }
main :: proc() {
    fmt.println(outer(1),outer(4))
}
