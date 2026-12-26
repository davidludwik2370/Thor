package main
import "core:fmt"
outer :: proc(x:$T) -> T { Box :: struct {item:T}; pack :: proc(v:T)->Box {return Box{item=v}}; return pack(x).item }
main :: proc() {
    fmt.println(outer(3),outer(true))
}
