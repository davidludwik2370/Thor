package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
main :: proc() {
    r:=Record{kind=.last,angle=2.5,side=7}
    fmt.println(r)
}
