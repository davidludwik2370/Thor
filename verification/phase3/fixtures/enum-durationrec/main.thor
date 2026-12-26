package main
import "core:fmt"
import "core:time"
R :: struct {value:time.Duration, flag:bool}
main :: proc() {
    r:=R{2000,true}
    fmt.println(r)
}
