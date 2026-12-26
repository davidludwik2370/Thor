package main
import "core:fmt"
import "thor:big"
N :: Integer(123456789012345678901234567890)
DOUBLE :: N + N
main :: proc() {
    a := DOUBLE
    defer delete(a)
    a += 1
    b := DOUBLE
    defer delete(b)
    text := big.to_string(b)
    defer delete(text)
    fmt.println(text, a == b + 1)
}
