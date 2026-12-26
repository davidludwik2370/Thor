package main

import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.group_integer(u32(12345))
    fmt.println(out)
}
