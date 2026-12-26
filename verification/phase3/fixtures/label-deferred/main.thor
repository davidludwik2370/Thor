package main
import "core:fmt"
label :: fn(n: int) -> string { x := f"item {n}"; defer delete(x); return f"({x})" }
main :: proc() {
    x ~:= label(2)
    fmt.println(x)
}
