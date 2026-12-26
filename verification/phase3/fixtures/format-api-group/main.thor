package main

import _ "thor:format" / group_integer
import "core:fmt"

main :: proc() {
    out ~:= group_integer(3_456_789)
    fmt.println(out)
}
