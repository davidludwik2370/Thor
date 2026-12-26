package main
import "core:fmt"
import "thor:big"
main :: proc() {
    p, ok := Rational("0x15", "-6")
    defer delete(p)
    q, good := big.parse_fraction("1/2", "3")
    defer big.destroy(&q)
    text := big.to_string(p)
    defer delete(text)
    fmt.println(text, ok, good, big.is_zero(q))
}
