package main
import "core:fmt"
D :: distinct f64
main :: proc() {
    x := D(5)
    fmt.println(x / 2,2 / x,-x,+x)
}
