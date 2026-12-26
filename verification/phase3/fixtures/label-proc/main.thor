package main
import "core:fmt"
label :: proc(n: int) -> string { return f"{n}" }
main :: proc() {
    x ~:= label(1)
    fmt.println(x)
}
