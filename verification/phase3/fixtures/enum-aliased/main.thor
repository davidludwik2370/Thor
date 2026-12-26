package main
import "core:fmt"
Pair :: struct { x,y:int }
touch :: proc(using p:^Pair,q:^Pair){x=2; q.y=x+1; x+=q.y}
main :: proc() {
    p:=Pair{1,1}
    touch(&p,&p)
    fmt.println(p)
}
