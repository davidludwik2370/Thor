package main
import "core:fmt"
outer :: proc(x:$T) -> T { Box :: struct {item:T}; pack :: proc(v:T)->Box {return Box{item=v}}; b:=pack(x); return b.item }
main :: proc() {
    fmt.println(outer(3),outer(true))
}
