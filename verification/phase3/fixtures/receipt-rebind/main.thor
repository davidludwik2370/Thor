package main
import "core:fmt"
Box :: struct { label: string }
main :: proc() {
    s := f"n={3}"
    b := Box{s}
    defer delete(b.label)
    fmt.println(b)
}
