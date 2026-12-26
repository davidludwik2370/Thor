package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
change :: proc(r:Record) -> Record {return Record{r.side+1, r.angle+2, .last}}
main :: proc() {
    r:=Record{1,45,.ordinary}
    s:=change(r)
    fmt.println(s)
}
