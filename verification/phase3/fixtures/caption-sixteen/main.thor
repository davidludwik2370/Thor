package main
import "core:fmt"
Box :: struct { label: string }
main :: proc() {
    b := Box{"0123456789abcdef"}
    fmt.println(b)
    fmt.println(len(b.label))
}
