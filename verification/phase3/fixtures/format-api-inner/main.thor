package main

import f "thor:format"
import "core:fmt"

mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}

main :: proc() {
    out ~:= f.format(width=mark(6), value=f"{mark(123)}")
    fmt.println(out)
}
