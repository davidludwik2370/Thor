package main
import "core:fmt"
label :: fn(n: int) -> string { x: string = f"v{n}"; return x }
main :: proc() {
    x ~:= label(3)
    fmt.println(x)
}
