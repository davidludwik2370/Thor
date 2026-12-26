package main
import "core:fmt"
LAST :: gap(3)+gap(4)
gap :: fn(x:int)->int { x+1 }
main :: proc(){fmt.println(LAST)}
