package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
select_value :: proc(using r:^Record) -> int {return switch kind {case .ordinary:1;case .special: 2;case .last: 3}}
main :: proc() {
    r:=Record{1,2,.special}
    fmt.println(select_value(&r))
}
