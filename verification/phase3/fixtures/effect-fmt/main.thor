package main
import "core:fmt"
@(no_alloc) output :: proc(n: int) { fmt.println("value", n) }
main :: proc() {
    output(3)
}
