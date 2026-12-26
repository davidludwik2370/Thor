package main
import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format("")
    fmt.println(out)
}
