package main
import "core:fmt"
inc :: proc(n:int) -> int { return n+1 }
body :: proc(n:int = 3) -> int { return inc(n) }
@(no_alloc) run :: proc() -> int { return body() }
main :: proc() {
    fmt.println(run())
}
