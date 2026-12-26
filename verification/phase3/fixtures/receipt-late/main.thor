package main
import "core:fmt"
Box :: struct { label: string }
wrap :: proc(i: int) -> Box { return {f"id {i}"} }
main :: proc() {
    x := wrap(2)
    defer delete(x.label)
    delete(x.label)
    x = wrap(8)
    fmt.println(x)
}
