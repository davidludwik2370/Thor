package main

import "core:fmt"
import b "thor:basic"

twice :: proc(x: int) -> int { return x+x }
main :: proc() {
    a ~:= make([]int, 1)
    r ~:= b.pmap(a[:0], twice, workers=-1)
    fmt.println(r)
}
