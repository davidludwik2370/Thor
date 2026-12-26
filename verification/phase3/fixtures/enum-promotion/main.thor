package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
update :: proc(using record: ^Record, special: bool) {
    if special {angle += 2; side = 9; kind = .last}
}
main :: proc() {
    r:=Record{1,45,.ordinary}
    update(&r,false)
    fmt.println(r)
    update(&r,true)
    fmt.println(r)
}
