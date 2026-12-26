package main
import "core:fmt"
import n "thor:big"
main :: proc() {
    z: n.Rational
    fmt.println(n.is_zero(z))
    n.set_fraction(&z, -5, 10)
    fmt.println(n.is_zero(z))
    n.destroy(&z)
    fmt.println(n.is_zero(z))
}
