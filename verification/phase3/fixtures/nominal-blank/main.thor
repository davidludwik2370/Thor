package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    x:Meter
    fmt.println(x,type_of(x)==Meter)
}
