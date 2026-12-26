package main
import "core:fmt"
inc :: proc(n:int) -> int { return n+1 }
@(no_alloc) apply :: proc(n:int) -> int { return inc(inc(n)) }
main :: proc() {
    fmt.println(apply(6))
}
