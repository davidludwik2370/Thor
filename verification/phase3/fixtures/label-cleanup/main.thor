package main
import "core:fmt"
label :: fn(n: int) -> string { x := f"n{n}"; i := len(x); delete(x); return f"len={i}" }
main :: proc() {
    x ~:= label(3)
    fmt.println(x)
}
