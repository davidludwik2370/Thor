package main
import "core:fmt"
import "thor:big"
Pair :: struct { a: Integer, tag: bool, b: Rational }
main :: proc() {
    p := Pair{tag=true}
    fmt.println(big.is_zero(p.a), p.tag, big.is_zero(p.b))
    p.a = Integer(300)
    p.b = Rational(2, 5)
    fmt.println(p.a == 300, p.b == Rational(2, 5))
    delete(p.a)
    delete(p.b)
}
