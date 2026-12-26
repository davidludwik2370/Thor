package main
import "core:fmt"
g :: fn(n:int) -> string { f"hi{n}" }
@(no_alloc) run :: proc() -> int { TEXT :: #run g(2); return len(TEXT) }
main :: proc() {
    fmt.println(run())
}
