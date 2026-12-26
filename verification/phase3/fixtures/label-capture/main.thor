package main
import "core:fmt"
label :: fn(s: string) -> string { return f"|{s}|" }
main :: proc() {
    s ~:= f"cat"
    x ~:> label(s)
    fmt.println(x)
}
