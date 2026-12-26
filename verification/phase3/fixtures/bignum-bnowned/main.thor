package main
import "core:fmt"
import "thor:big"
produce :: proc() -> Integer {
    v := Integer(21)
    defer delete(v)
    return v
}
main :: proc() {
    a := produce()
    b := a
    delete(a)
    text := big.to_string(b)
    defer delete(text)
    fmt.println(text)
    delete(b)
}
