package main

import f "thor:format" / group_integer
import "core:fmt"

main :: proc() {
    group_integer := 15
    out ~:= f.group_integer(group_integer)
    fmt.println(out)
}
