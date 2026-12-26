package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> Box { if i == 4 { return {f"yes {i}"} }; return {f"no {i}"} }
main :: proc() {
    x := wrap(4)
    defer delete(x.label)
    fmt.println(x)
}
