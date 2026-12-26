package main
import "core:fmt"
Box :: struct { label: string }
wrap :: fn(n: int) -> Box { if n == 1 { return {f"n={n}"} }; return wrap(n-1) }
main :: proc() {
    n := 3
    b := wrap(n)
    defer delete(b.label)
    fmt.println(b)
}
