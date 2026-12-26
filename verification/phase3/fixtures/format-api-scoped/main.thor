package main

import f "thor:format"
import "core:fmt"

show :: proc(x: int) {
    tag ~:= f.format_plain(x, width=3)
    if x == 1 { fmt.println(tag); return }
    fmt.println(len(tag))
}

main :: proc() {
    show(1)
    show(2)
}
