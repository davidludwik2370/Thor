package main
import "core:fmt"
twice :: proc(a,b: ^int) { a^ += 1; b^ *= a^ }
main :: proc() {
    x := 2
    twice(&x, &x)
    fmt.println(x)
}
