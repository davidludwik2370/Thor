package main
import "core:fmt"
main :: proc() {
    a := Rational(999995, 100)
    defer delete(a)
    fmt.println(f"{a:.4g} {a:.3E} {a:.7G} {a:,.1f}")
    fmt.println(f"{Rational(1, 10000):.3g} {Rational(1, 100000):.3g} {Rational(0,1):e}")
}
