package main
import "core:fmt"

main :: proc() {
    s:="before"
    defer fmt.println(s)
    s="after"
    fmt.println(s)
}
