package main
import "core:fmt"
@(no_alloc) skip :: proc(b:bool) -> bool { return !b || b }
main :: proc() {
    fmt.println(skip(false))
}
