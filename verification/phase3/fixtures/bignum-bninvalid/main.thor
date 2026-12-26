package main
import "core:fmt"
import "thor:big"
main :: proc() {
    invalid, ok := big.parse_rational("1__2/0")
    defer big.destroy(&invalid)
    other, also := big.parse_integer("0x_1")
    defer big.destroy(&other)
    fmt.println(ok, big.is_zero(invalid), also, big.is_zero(other))
}
