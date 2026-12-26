package main

import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format_spec(u16(42), false, width=8, verb='X', precision=5, plus=false, space=false, zero=true, alternate=true)
    fmt.println(out)
}
