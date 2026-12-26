package main
import "core:fmt"
inc :: proc(x:int) -> int { return x+1 }
@(no_alloc) use :: proc(x:int) -> int { k := inc; return k(x) }
main :: proc() {
    fmt.println(use(9))
}
