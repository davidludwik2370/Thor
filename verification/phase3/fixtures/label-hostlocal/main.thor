package main
import "core:fmt"
label :: fn(n: int) -> string { f"n={n}" }
main :: proc() {
    x := #run label(3)
    defer delete(x)
    fmt.println(x)
}
