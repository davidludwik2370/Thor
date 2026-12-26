package main
import "core:fmt"
import "thor:big"
R :: Rational(2,3)
Q :: R + 0.1
main :: proc() {
    v := Q
    defer delete(v)
    text := big.to_string(v)
    defer delete(text)
    fmt.println(text)
}
