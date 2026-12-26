package main
import "core:fmt"
main :: proc() {
    x := Integer(3.0)
    defer delete(x)
    y := Integer(i64(-3))
    defer delete(y)
    fmt.println(x+y == 0)
}
