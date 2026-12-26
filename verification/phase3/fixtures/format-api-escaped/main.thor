package main

import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format(12, 5, .Right, '\u002B')
    fmt.println(out)
}
