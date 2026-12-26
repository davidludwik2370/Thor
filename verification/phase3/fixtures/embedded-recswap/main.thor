package main
import "core:fmt"
Pair :: struct { a, b: Integer }
main :: proc() {
    p := Pair{Integer(1), Integer(2)}
    p.a, p.b = p.b, p.a
    p.b = p.b
    fmt.println(p.a == 2, p.b == 1)
    delete(p.a)
    delete(p.b)
}
