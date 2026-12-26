package main
import "core:fmt"
import "thor:big"
main :: proc() {
    x: Integer = 99999999999999999 * 99999999999999999
    defer delete(x)
    t := big.to_string(x)
    defer delete(t)
    power := Rational(2, 3)**-3
    defer delete(power)
    fmt.println(t, power == Rational(27, 8))
}
