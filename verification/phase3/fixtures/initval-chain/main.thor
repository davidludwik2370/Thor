package main
import "core:fmt"
LAST :: BASE*2+1
BASE :: gap(3)
gap :: fn(x:int)->int { x+1 }
main :: proc(){fmt.println(LAST)}
