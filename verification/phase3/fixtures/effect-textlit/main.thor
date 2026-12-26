package main
import "core:fmt"
@(no_alloc) n :: proc() -> int { a := "abc"; return len(a) }
main :: proc() {
    fmt.println(n())
}
