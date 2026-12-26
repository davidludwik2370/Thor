package main

import f "thor:format"
import "core:fmt"

mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}

main :: proc() {
    out ~:= f.format(width=mark(5), value=mark(123), fill='.')
    fmt.println(f"<{out:.3s}>")
}
