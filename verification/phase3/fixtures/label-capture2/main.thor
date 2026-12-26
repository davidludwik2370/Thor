package main
import "core:fmt"
label :: fn(s: string) -> string { return f"|{s}|" }
main :: proc() {
    q := 13
    x ~:= label(f"q={q}")
    fmt.println(x)
}
