package main
import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format_spec(42, false, width=8, verb='x', precision=-1, plus=false, space=false, zero=true, alternate=true)
    fmt.println(out)
}
