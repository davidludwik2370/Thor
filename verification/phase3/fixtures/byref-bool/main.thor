package main
import "core:fmt"
flip :: proc(dst: ^bool) { dst^ = !dst^ }
main :: proc() {
    x := true
    flip(&x)
    fmt.println(x)
}
