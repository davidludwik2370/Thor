package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:=Record{1,45,.ordinary}
    r.side, r.angle, r.kind = f64(r.angle), Degrees(r.side), .last
    fmt.println(r)
}
