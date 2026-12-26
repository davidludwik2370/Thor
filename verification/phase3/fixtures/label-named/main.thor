package main
import "core:fmt"
label :: fn(n: int) -> string { x := f"item {n}"; return x }
main :: proc() {
    x := label(4)
    defer delete(x)
    fmt.println(x)
}
