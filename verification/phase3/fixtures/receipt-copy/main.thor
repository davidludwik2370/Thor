package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> Box { x := Box{f"id {i}"}; return x }
main :: proc() {
    x := wrap(4)
    defer delete(x.label)
    fmt.println(x)
}
