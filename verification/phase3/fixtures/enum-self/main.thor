package main
import "core:fmt"
Pair :: struct { x,y:int }
flip :: proc(using p:^Pair) {x,y=y,x}
main :: proc() {
    p:=Pair{2,3}
    flip(&p)
    fmt.println(p)
}
