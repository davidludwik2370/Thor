package main
import "core:fmt"
A :: gap(3)
gap :: fn(x:int)->int { x+1 }
#assert(A==4)
main :: proc(){fmt.println(A)}
