package main
import "core:fmt"
outer :: proc($N:int) -> int { next :: proc(x:$T) -> int {when T == bool {return N+3} else {return x+N}}; return next(5) + next(false) }
main :: proc() {
    fmt.println(outer(1),outer(4))
}
