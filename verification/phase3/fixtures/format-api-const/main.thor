package main

import f "thor:format"
import "core:fmt"

GROUPED :: 1 < 2

main :: proc() {
    out ~:= f.format_options(-1234, GROUPED, width=10, fill='_')
    fmt.println(out)
}
