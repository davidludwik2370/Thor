package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    v := Meter(9)
    v *= 3
    v -= 2
    v /= 4
    v %= 5
    fmt.println(v, type_of(v)==Length)
}
