package main
import "core:fmt"
main :: proc() {
    if true {
        Pair :: struct { a, b: int }
        x := Pair{4, 5}
        fmt.println(x)
    }
    Pair :: struct { b, a: int }
    y := Pair{6, 7}
    fmt.println(y)
}
