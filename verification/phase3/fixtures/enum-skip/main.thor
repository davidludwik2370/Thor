package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:=Record{1,45,.ordinary}
    r.side, r.angle, r.kind = switch {case false: 3,60,.special
    case: break}
    fmt.println(r)
}
