package main
import "core:fmt"
label :: fn(n: int) -> string { x := f"item {n}"; b := x; return b }
main :: proc() {
    x ~:= label(4)
    fmt.println(x)
}
