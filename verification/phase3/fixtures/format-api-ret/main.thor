package main

import f "thor:format"
import "core:fmt"

digits :: proc(x: int) -> string {
    return f.group_integer(x)
}

main :: proc() {
    out ~:= digits(-2345)
    fmt.println(out)
}
