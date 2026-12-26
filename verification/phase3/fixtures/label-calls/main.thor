package main
import "core:fmt"
label :: fn(s: string) -> string { f"|{s}|" }
main :: proc() {
    x ~:= label(f"abc")
    fmt.println(x)
}
