package main
import "core:fmt"

@(unused) vacant :: proc() -> int {return 8}
main :: proc() {
    fmt.println("vacant")
}
