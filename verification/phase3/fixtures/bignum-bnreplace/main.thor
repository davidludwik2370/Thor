package main
import "core:fmt"
import "thor:big"
main :: proc() {
    q := big.fraction(denominator=-6, numerator=4)
    defer big.destroy(&q)
    old := big.clone(q)
    defer big.destroy(&old)
    err := big.try_set_fraction(&q, 2, 0)
    fmt.println(err == .Division_by_Zero, big.equal(old, q))
    big.set_fraction(&q, 3, 9)
    left := big.to_string(old)
    defer delete(left)
    right := big.to_string(q)
    defer delete(right)
    fmt.println(left, right)
}
