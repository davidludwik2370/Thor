package main
import "core:fmt"
Flag :: distinct bool
Row :: struct {a: int, b:Flag, c:bool}
main :: proc() {
    r:=Row{12, true,false}
    fmt.println(r.b, r.c)
}
