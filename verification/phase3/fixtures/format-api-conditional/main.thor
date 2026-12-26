package main

import f "thor:format"
import "core:fmt"

main :: proc() {
    if false { skip ~:= f.format(7, -2); fmt.println(skip) }
    ok ~:= f.format(true, width=6, fill='_')
    fmt.println(ok)
}
