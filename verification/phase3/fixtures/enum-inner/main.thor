package main
import "core:fmt"
Pair :: struct { x,y:int }
Row :: struct {link:Pair, z:int}
next :: proc(using r:^Row){ link.x+=z; link.y=link.x+1}
main :: proc() {
    r:=Row{Pair{1,2},6}
    next(&r)
    fmt.println(r.link)
}
