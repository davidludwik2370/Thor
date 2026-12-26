package main
import "core:fmt"
import "thor:big"
twice :: proc(v: $T) -> T { return v + v }
main :: proc() {
    i := twice(Integer(7))
    defer delete(i)
    r := twice(Rational(5, 6))
    defer delete(r)
    a := big.to_string(i)
    defer delete(a)
    b := big.to_string(r)
    defer delete(b)
    fmt.println(twice(6), a, b)
}
