package main

import "thor:basic"
import f "thor:format"
import "core:fmt"

main :: proc() {
    inputs := [2]int{100, 2200}
    out ~:= f.format(value=basic.sum(inputs[:]), grouping=true)
    fmt.println(out)
}
