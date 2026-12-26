package main

import "core:fmt"
import b "thor:basic"

twice :: proc(x: int) -> int { return x+x }
main :: proc() {
    a := make([]int, 1)
    old := a
    delete(a)
    r ~:= b.pmap(old, twice)
    fmt.println(r)
}
