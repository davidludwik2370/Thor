package main
import "core:fmt"
Point :: struct { x: int, good: bool }
main :: proc() {
    a: int
    b, c: bool
    s: string
    p: Point
    p.x = a+1
    fmt.println(a, b, c, len(s), p.x, p.good)
    a = 7
    b = true
    fmt.println(a, b, c)
}
