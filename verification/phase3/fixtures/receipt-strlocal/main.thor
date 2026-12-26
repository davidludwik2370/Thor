package main
import "core:fmt"
Box :: struct { label: string }
main :: proc() {
    x := Box{f"id {4}"}
    defer delete(x.label)
    fmt.println(x)
}
