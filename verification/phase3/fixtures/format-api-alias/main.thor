package main
import f "thor:format"
import "core:fmt"

main :: proc() {
    out ~:= f.format(f"{12}", width=5)
    fmt.println(out)
}
