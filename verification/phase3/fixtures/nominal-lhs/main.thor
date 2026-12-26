package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    x := Meter(8)
    fmt.println(3+x, 4<x, -x, x*2, x/3, x%3)
}
