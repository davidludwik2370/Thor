package main
import "core:fmt"
label :: fn(n: int) -> string { f"n={n}" }
main :: proc() {
    x := label(3)
    fmt.println(x)
    delete(x)
}
