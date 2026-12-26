package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> Box { return Box{f"id {i}"} }
main :: proc() {
    x := wrap(7)
    y := x
    defer delete(y.label)
    fmt.println(x.label, y.label)
}
