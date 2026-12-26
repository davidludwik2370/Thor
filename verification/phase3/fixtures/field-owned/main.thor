package main
import "core:fmt"
main :: proc() {
    for i in 1..=2 {
        x ~:= f"n={i}"
        defer fmt.println(x)
        fmt.println(len(x))
    }
    y := f"result={4+5}"
    defer delete(y)
    fmt.println(y)
    z := f!"twice {7*2}"
    fmt.println(z)
    delete(z)
}
