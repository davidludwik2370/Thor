package main
import "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= format.format(40)
    fmt.println(out)
}
