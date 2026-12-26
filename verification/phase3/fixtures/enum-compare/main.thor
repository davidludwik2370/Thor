package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:=Record{1,45,.ordinary}
    fmt.println(r.kind==.ordinary, r.side==1, r.angle==45)
}
