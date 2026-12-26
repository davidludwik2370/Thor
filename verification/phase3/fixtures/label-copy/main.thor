package main
import "core:fmt"
import "core:strings"
label :: fn(s:string) -> string { x ~:= f"({s})"; return strings.clone(x) }
main :: proc() {
    x ~:= label("abc")
    fmt.println(x)
}
