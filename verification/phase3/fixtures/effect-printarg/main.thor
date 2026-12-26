package main
import "core:fmt"
@(no_alloc) output :: proc(n: int) { fmt.println(n+1) }
main :: proc() {
    output(3)
}
