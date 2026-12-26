package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
id :: proc(value:$T) -> T {return value}
main :: proc() {
    r:=Record{1,45,.last}
    a:=id(r)
    fmt.println(a.kind)
}
