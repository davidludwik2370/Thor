package main

import "core:fmt"
import b "thor:basic"

twice :: proc(x: $T) -> T { return x+x }
inner :: proc(x: int) -> int {
    row ~:= make([]int, 2)
    row[0] = x
    row[1] = 1
    values ~:= b.pmap(row, twice, workers=8)
    return values[0]+values[1]
}

main :: proc() {
    a ~:= make([]int, 2)
    a[0] = 4
    a[1] = -5
    r ~:= b.pmap(a, inner)
    fmt.println(r)
    e ~:= b.pmap(a[:0], inner)
    fmt.println(e)
}
