package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
update :: proc(using record: ^Record, special: bool) {
    if special {record^ = Record{7,32,.last}; side += 1}
}
main :: proc() {
    r:=Record{1,45,.ordinary}
    update(&r,false)
    fmt.println(r)
    update(&r,true)
    fmt.println(r)
}
