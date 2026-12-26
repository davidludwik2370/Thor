package main
import "core:fmt"
label :: fn(n: int) -> string { x ~:= f"item {n}"; if n>0 { return f"({x})" }; return f"[{x}]" }
main :: proc() {
    x ~:> label(1)
    y ~:= label(-1)
    fmt.println(x, y)
}
