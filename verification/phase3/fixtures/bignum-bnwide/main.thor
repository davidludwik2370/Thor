package main
import "core:fmt"
import "thor:big"
main :: proc() {
    high: u128 = 340282366920938463463374607431768211455
    low: i64 = -9223372036854775808
    x := Integer(high)
    defer delete(x)
    y := Integer(low)
    defer delete(y)
    text := big.to_string(x+y)
    defer delete(text)
    fmt.println(text)
}
