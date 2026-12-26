package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> Box { label := f"id {i}"; return {label} }
main :: proc() {
    x := wrap(4)
    defer delete(x.label)
    fmt.println(x)
}
