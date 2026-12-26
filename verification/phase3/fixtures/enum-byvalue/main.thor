package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
decode :: proc(using r: Record) -> (f64, Degrees, Kind) {return side,angle,kind}
main :: proc() {
    r:=Record{3,90,.last}
    a,b,c:=decode(r)
    fmt.println(a,b,c)
}
