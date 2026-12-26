package main
import "core:fmt"
g :: fn(n:int) -> string { f"hi{n}" }
TEXT :: #run g(2)
@(no_alloc) run :: proc() -> int { return len(TEXT) }
main :: proc() {
    fmt.println(run())
}
