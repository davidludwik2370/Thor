package main

import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format_spec("AλB", false, width=4, verb='s', precision=2, plus=false, space=false, zero=false, alternate=false)
    fmt.println(out)
}
