package main
import "core:fmt"
import "core:strings"
label :: fn(s:string) -> string { strings.clone(s) }
main :: proc() {
    x ~:= label("")
    fmt.println(len(x))
}
