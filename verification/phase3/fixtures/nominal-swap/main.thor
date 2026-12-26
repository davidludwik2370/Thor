package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    a,b:Meter = 3,5
    a,b=b,a
    fmt.println(a,b)
}
