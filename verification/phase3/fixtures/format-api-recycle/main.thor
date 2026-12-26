package main

import f "thor:format"
import "core:fmt"

main :: proc() {
    source := f.format(10001, true)
    copy := source
    out ~:= f.format(copy)
    delete(source)
    fmt.println(out)
}
