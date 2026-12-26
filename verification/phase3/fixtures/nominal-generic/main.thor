package main
import "core:fmt"
Meter :: distinct int
Length :: Meter
Other :: distinct int
kind :: proc(x:$T)->int { when T == Length {return 1} else {return 2} }
main :: proc() {
    fmt.println(kind(Length(1)),kind(Other(1)),kind(1))
}
