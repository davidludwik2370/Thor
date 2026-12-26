package main
import "core:fmt"
import "core:strings"
label :: fn(s:string) -> string { strings.clone(s) }
main :: proc() {
    x := #run label("abc")
    defer delete(x)
    fmt.println(x)
}
