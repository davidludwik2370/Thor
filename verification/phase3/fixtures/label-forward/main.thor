package main
import "core:fmt"
label :: fn(n: int) -> string { x := f"item {n}"; return x }
forward :: fn(n: int) -> string { return label(n) }
main :: proc() {
    x ~:= forward(1)
    fmt.println(x)
}
