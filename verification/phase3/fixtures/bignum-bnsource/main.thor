package main
import "core:fmt"
import "thor:big"
main :: proc() {
    half := Rational(1/2)
    defer delete(half)
    old := half
    half = half
    defer delete(old)
    fmt.println(big.equal(half,old), half == Rational(1,2))
}
