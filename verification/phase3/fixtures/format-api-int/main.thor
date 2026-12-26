package main
import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format(42, grouping=true, align=.Center, fill='■', width=5)
    fmt.println(out)
}
