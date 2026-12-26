package main
import "core:fmt"

@(no_alloc,vet_ignore={.fn}) keep :: proc(x:int)->int {return x+5}
main :: proc() {
    fmt.println(keep(3))
}
