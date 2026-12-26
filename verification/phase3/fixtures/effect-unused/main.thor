package main
import "core:fmt"
@(no_alloc) unused :: proc() { x := [1,2]; _ = x[1] }
main :: proc() {
    fmt.println(21)
}
