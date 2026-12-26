package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:=Record{1,45,.ordinary}
    r.side+=2
    r.angle-=2
    r.kind+=Kind.special
    fmt.println(r)
}
