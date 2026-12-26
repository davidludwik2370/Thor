package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    a := [2]Length{2, Meter(6)}
    fmt.println(a[-1] + a[0],type_of(a[0])==Length)
}
