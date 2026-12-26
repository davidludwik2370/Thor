package main
import "core:fmt"
inc :: proc(x:int) -> int { return x+1 }
@(no_alloc) run :: proc(x:int) -> int { cb :: inc; return cb(x) }
main :: proc() {
    fmt.println(run(41))
}
