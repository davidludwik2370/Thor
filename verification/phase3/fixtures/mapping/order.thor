package main

import "core:fmt"
import b "thor:basic"

echo :: proc(x: int) -> int {
    fmt.println(x)
    return x+x
}

main :: proc() {
    a ~:= make([]int, 4)
    a[0] = 1
    a[1] = 2
    a[2] = 3
    a[3] = 4
    m ~:= b.pmap(a, echo, workers=2)
    fmt.println(m)
}
