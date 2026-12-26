package main
import "core:fmt"
Pair :: struct { x,y:int }
next :: proc(using p:^Pair){if x>2 {return};x+=4; y=x+1}
main :: proc() {
    p:=Pair{1,2}
    next(&p)
    next(&p)
    fmt.println(p)
}
