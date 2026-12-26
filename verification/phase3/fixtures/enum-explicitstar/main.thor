package main
import "core:fmt"
Pair :: struct { x,y:int }
flip :: proc(p:^Pair) {p^.x,p^.y=p^.y,p^.x}
main :: proc() {
    p:=Pair{2,3}
    flip(&p)
    fmt.println(p)
}
