package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    x := Meter(3)
    x = 4
    fmt.println(x)
}
