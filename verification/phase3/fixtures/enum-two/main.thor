package main
import "core:fmt"
Pair :: struct { x,y:int }
Tag :: struct {ok: bool}
read :: proc(using p:^Pair,using t:^Tag){ok = x<y; x+=y}
main :: proc() {
    p:=Pair{1,2}
    t:Tag
    read(&p,&t)
    fmt.println(p.x,t.ok)
}
