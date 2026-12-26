package main
import "core:fmt"
@(no_alloc)
inc :: proc(n:int) -> int { return n+1 }
main :: proc() {
    fmt.println(inc(12))
}
