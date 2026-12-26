package main
import "core:fmt"

@(no_alloc)
do_it :: proc(n:int) -> int { return plus(n) }
main :: proc() {
    fmt.println(do_it(3))
}
