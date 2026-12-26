package main
import "core:fmt"
label :: fn(n:int) -> string { a := f"ok {n}"; b := a; c := b; return c }
main :: proc() {
    v ~:= label(7)
    fmt.println(v)
}
