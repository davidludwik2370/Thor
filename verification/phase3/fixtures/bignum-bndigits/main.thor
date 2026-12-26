package main
import "core:fmt"
import n "thor:big"
main :: proc() {
    value, ok := n.parse_integer("1234567890123456789012345678901234567890")
    defer n.destroy(&value)
    text := n.to_string(value)
    defer delete(text)
    fmt.println(ok, text)
    bad, valid := n.parse_rational("0.3xyz")
    defer n.destroy(&bad)
    fmt.println(valid, n.is_zero(bad))
}
