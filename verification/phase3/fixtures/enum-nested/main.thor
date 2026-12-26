package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
Pair :: struct {a, b: Record}
main :: proc() {
    p:Pair
    p.a.kind=.last
    p.b.angle=3.5
    fmt.println(p.a.kind,p.b.angle)
}
