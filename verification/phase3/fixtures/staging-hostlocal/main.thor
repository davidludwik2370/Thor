package main
import "core:fmt"
import "thor:big"
combine :: fn(x: Rational, y: Rational) -> Rational {
    v := x + y
    defer delete(v)
    return v
}
R :: #run combine(Rational(2, 9), Rational(4, 9))
main :: proc() {
    a := #run combine(R, Rational(7, 9))
    defer delete(a)
    v := big.to_string(a)
    defer delete(v)
    fmt.println(v)
}
