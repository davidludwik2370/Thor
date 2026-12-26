package main
import "core:fmt"
Pair :: struct { x,y:int }
inc :: proc(x:^int){x^+=1}
next :: proc(using p:^Pair){inc(&x); inc(&p.y)}
main :: proc() {
    p:=Pair{1,2}
    next(&p)
    fmt.println(p)
}
