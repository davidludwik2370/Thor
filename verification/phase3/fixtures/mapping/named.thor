package main

import "core:fmt"
import b "thor:basic"

twice :: proc(x: int) -> int { return x+x }
increment :: proc(x: int) -> int { return x+1 }
width :: proc() -> int {
    fmt.println(91)
    return 3
}

main :: proc() {
    a ~:= make([]int, 5)
    a[0] = 3
    a[1] = -5
    a[2] = 1
    a[3] = 7
    a[4] = 3
    cb := twice
    cb = increment
    rows ~:= b.pmap(workers=width(), calculate=cb, jobs=a, result_type=int)
    fmt.println(rows)
    fmt.println(a)
}
