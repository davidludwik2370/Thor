package main

import * "thor:basic"
import "core:fmt"

capacity :: proc(ok: bool) -> (int, int, bool) {
    return 0, 3, ok
}

parts :: proc(ok: bool) {
    Total :: 12
    _, count :> capacity(ok) or_else (_, 4)
    rows ~:> [Total / count for _ in 0..<count]
    fmt.println(rows)
}

main :: proc() {
    parts(true)
    parts(false)
}
