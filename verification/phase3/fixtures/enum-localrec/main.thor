package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    R :: struct {mode: Kind, x: f64}
    r:=R{.last,4}
    fmt.println(r)
}
