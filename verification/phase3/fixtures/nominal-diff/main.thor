package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
main :: proc() {
    x := Meter(5)
    a := Length(8)
    b := Other(9)
    fmt.println(type_of(x)==Length,type_of(a)==Other,type_of(b)==int)
}
