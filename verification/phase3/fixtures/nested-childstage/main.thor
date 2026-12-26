package main
import "core:fmt"
outer :: proc($N:int) -> int { next :: proc($M:int,x:int) -> int { return N+M+x }; return next(1,2)+next(2,3) }
main :: proc() {
    fmt.println(outer(1),outer(4))
}
