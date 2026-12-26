package main
import "core:fmt"
import b "thor:big" / fraction, to_string, try_set_fraction
mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}
main :: proc() {
    q := fraction(denominator=mark(-8), numerator=mark(6))
    defer b.destroy(&q)
    first := to_string(q)
    defer delete(first)
    err := try_set_fraction(&q, denominator=mark(5), numerator=q.numerator)
    second := to_string(q)
    defer delete(second)
    fmt.println(first, second, err != .Division_by_Zero)
}
