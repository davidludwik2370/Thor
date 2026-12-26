package main
import "core:fmt"
main :: proc() {
    a := Integer(-7)
    defer delete(a)
    a %%= 3
    a <<= 4
    a /= 5
    a -= 2
    fmt.println(a == 4)
}
