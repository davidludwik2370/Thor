package main
import "core:fmt"
Pair :: struct { x,y:int }
shift :: proc(using p:^Pair){defer x+=3; y=x; x=5}
main :: proc() {
    p:=Pair{1,1}
    shift(&p)
    fmt.println(p)
}
