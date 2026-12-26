package main
import "core:fmt"
outer :: proc(x:$T) -> T { next :: proc($U:typeid,y:U) -> U { return y }; return next(T,x) }
main :: proc() {
    fmt.println(outer(1),outer(true))
}
