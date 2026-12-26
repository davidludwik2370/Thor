package main
import "core:fmt"
import "thor:big"
main :: proc() {
    q: Rational = 1/3 + 0.25
    defer delete(q)
    n := q.numerator
    defer delete(n)
    d := q.denominator
    defer delete(d)
    text := big.to_string(q)
    defer delete(text)
    fmt.println(text, n == 7, d == 12)
}
