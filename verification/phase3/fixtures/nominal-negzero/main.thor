package main
import "core:fmt"
D :: distinct f64
main :: proc() {
    v := D(0)
    v = -v
    fmt.println(v)
}
