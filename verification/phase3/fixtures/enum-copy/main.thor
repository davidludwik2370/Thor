package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:=Record{1,45,.ordinary}
    s:=r
    s.kind=.special
    r.angle=20
    fmt.println(r.kind,s.kind,r.angle,s.angle)
}
