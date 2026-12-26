package main
import "thor:basic"

main :: proc() {
    a ~:= Integer(0)
    x ~:> Rational(8, 12)
    a = x.numerator
    a += 3
    basic.print(a, x, Rational(a), a * 0)
}
