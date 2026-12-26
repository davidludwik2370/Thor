package main
import "core:fmt"
Step :: enum u8 {zero, active=9, pending}
Row :: struct {yes:bool, tag:Step, amount:i16, total:int}
main :: proc() {
    r:=Row{true, .active, -3, 9}
    fmt.println(r)
}
