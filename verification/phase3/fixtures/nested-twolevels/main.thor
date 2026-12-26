package main
import "core:fmt"
outer :: proc($N:int) -> int { next :: proc($M:int,x:int) -> int { sub :: proc(y:int) -> int {return N+M+y}; return sub(x) }; return next(1,2)+next(2,3) }
main :: proc() {
    fmt.println(outer(1),outer(4))
}
