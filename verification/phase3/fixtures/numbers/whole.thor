package main
import "thor:basic"

main :: proc() {
    a := Integer(10)
    b := Integer(20)
    defer delete(b)
    c := a
    a, b = b, a + 1
    a *= 2
    basic.print(a, b, c)
    delete(c)
    delete(a)
}
