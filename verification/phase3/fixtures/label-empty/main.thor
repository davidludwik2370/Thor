package main
import "core:fmt"
label :: fn() -> string { "" }
main :: proc() {
    x ~:= label()
    fmt.println(len(x))
}
