package main
import "core:fmt"
LAST :: BASE*2+1
BASE :: #run gap(3)
gap :: proc(x:int)->int { return x+1 }
main :: proc(){fmt.println(LAST)}
