package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
plus :: fn(x:Meter)->Length {x+3}
SIZE :: #run plus(5)
main :: proc() {
    fmt.println(SIZE,type_of(SIZE)==Length)
}
