package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Degrees :: distinct f64
Record :: struct {side:f64, angle:Degrees, kind:Kind}
Name :: struct {name: string, row: Record}
main :: proc() {
    n:=Name{"ok",Record{1,45,.last}}
    fmt.println(n)
}
