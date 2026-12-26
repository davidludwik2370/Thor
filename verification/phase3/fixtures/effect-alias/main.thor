package main
import "core:fmt"
inc :: proc(x:int) -> int { return x+1 }
twice :: proc(x:int) -> int { return x*2 }
@(no_alloc)
run :: proc(x:int) -> int { k := inc; j := k; return j(x) }
main :: proc() {
    fmt.println(run(5),run(-1))
}
