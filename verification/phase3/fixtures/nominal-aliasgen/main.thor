package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
make_value :: fn($T:typeid, n:int)->T { return T(n) }
main :: proc() {
    fmt.println(make_value(Meter,2),make_value(Other,4))
}
