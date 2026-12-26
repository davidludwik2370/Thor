package main
import "core:fmt"
Pair :: struct { x,y:int }
read :: proc(using p:Pair) -> int {return x+y}
main :: proc() {
    p:=Pair{1,2}
    fmt.println(read(p))
}
