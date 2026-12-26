package main
import "core:fmt"
Pair :: struct { x,y:int }
add :: proc(p:^Pair){p.x+=p.y}
wrap :: proc(p:^Pair){add(p); add(p)}
main :: proc() {
    p:=Pair{2,3}
    wrap(&p)
    fmt.println(p)
}
