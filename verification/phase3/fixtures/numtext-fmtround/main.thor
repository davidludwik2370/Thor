package main
import "core:fmt"
main :: proc() {
    a := Rational(1, 8)
    b := Rational(3, 8)
    defer delete(a)
    defer delete(b)
    fmt.println(f"{a:.2f} {b:.2f} {-a:.2f} {-b:.2F} {a:.1%}")
    fmt.println(f"{a} {a:s} {a:w} {a:T} {a:+08v}")
}
