package main
import "core:fmt"
text :: fn(n:int) -> string { if n == 0 { return f"end" }; return text(n-1) }
main :: proc() {
    v ~:= text(3)
    fmt.println(v)
}
