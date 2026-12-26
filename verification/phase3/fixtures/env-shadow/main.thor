package main
import "core:fmt"
A :: -2
B :: 3 + A
main :: proc() {
    xs ~:= [A + B for A in 1..=3]
    fmt.println(xs[0], xs[-1], B)
}
