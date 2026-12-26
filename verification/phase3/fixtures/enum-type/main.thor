package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:Record
    fmt.println(type_of(r.side)==f64,type_of(r.angle)==Degrees,type_of(r.kind)==Kind)
}
