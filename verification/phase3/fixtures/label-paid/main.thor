package main
import "core:fmt"
label :: fn(n:int) -> string { a := f"ok {n}"; delete(a); return f"{n}" }
main :: proc() {
    v ~:= label(7)
    fmt.println(v)
}
