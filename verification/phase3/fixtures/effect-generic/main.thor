package main
import "core:fmt"
twice :: proc(n:$T) -> T { return n+n }
@(no_alloc) run :: proc(n:int) -> int { return twice(n) }
main :: proc() {
    fmt.println(run(8))
}
