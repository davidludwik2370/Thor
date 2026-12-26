package main
import "thor:basic"

main :: proc() {
    x: Rational = 1 / 3 + 0.25
    defer delete(x)
    n := x.numerator
    d := x.denominator
    x = Rational(-2, -3) ** -3
    basic.print(x, n, d)
    delete(n)
    delete(d)
}
