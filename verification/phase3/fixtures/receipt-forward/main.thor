package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(i: int) -> Box { return Box{f"id {i}"} }
again :: fn(n: int) -> Box { return wrap(n + 1) }
main :: proc() {
    x := again(4)
    defer delete(x.label)
    fmt.println(x)
}
