package main
import "core:fmt"
Value :: distinct u128
main :: proc() {
    x:Value = 18446744073709551617
    x *= 3
    fmt.println(x)
}
