package main
import "core:fmt"
l :: fn(n:int) -> string { n>0 ? f"n{n}" : "" }
main :: proc() {
    x ~:= l(0)
    fmt.println(len(x))
}
