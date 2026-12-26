package main
import "core:fmt"
label :: fn(n:int) -> string { f"{n}" }
main :: proc() {
    for n in [1,2,3] { v ~:= label(n)
    fmt.println(v) }
}
