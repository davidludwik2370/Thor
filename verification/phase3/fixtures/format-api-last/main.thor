package main

import f "thor:format"
import "core:fmt"

mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}

main :: proc() {
    out ~:= f.format_plain(mark(123), mark(5), .Left, '.')
    fmt.println(out)
}
