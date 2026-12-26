package main
import "core:fmt"
A :: true || gap(2)
gap :: fn(x:int)->bool { x==0 }
main :: proc(){fmt.println(A)}
