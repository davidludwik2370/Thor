package main
import "core:fmt"

@(vet_ignore={.pure})
keep :: proc(x:int)->int {return x+1}
main :: proc() {
    fmt.println(keep(6))
}
