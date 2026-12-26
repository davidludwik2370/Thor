package main
import "core:fmt"
change :: proc(a: ^int) -> int { a^ += 2; return a^ }
work :: proc(a: ^int) { a^ += change(a) }
main :: proc() {
    x := 3
    work(&x)
    fmt.println(x)
}
