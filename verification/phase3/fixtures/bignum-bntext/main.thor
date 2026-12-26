package main
import "core:fmt"
import "thor:big"
main :: proc() {
    a, ok := Integer("-0xA_B")
    defer delete(a)
    b, valid := Rational("0.1(6)e+1")
    defer delete(b)
    text ~:= big.to_string(b)
    fmt.println(a == -171, ok, text, valid)
}
