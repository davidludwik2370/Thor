package main
import "core:fmt"
label :: fn(n: int) -> string { f"static {n}" when true else f"unused" }
main :: proc() {
    x ~:= label(3)
    fmt.println(x)
}
