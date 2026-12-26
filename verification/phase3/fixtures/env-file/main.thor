package main
import "core:fmt"
PUBLIC :: WORD + "!"
main :: proc() {
    assert(COUNT > 1)
    fmt.println(PUBLIC, letters())
}
