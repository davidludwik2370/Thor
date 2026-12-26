package main
import "core:fmt"
label :: fn(s: string) -> string { return f"|{s}|" }
main :: proc() {
    x ~:> label("cat")
    fmt.println(x)
}
