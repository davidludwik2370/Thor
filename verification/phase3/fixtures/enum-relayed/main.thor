package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
choose :: proc(r:Record) -> Kind {return r.kind}
main :: proc() {
    r:=Record{1,45,.special}
    fmt.println(choose(r))
}
