package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> (x: Box) { return Box{f"id {i}"} }
main :: proc() {
    x := wrap(4)
    defer delete(x.label)
    fmt.println(x)
}
