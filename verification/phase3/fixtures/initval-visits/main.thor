package main
import "core:fmt"
B :: [x+i for x,i in A if x>2]
A :: [2,4,6]
main :: proc(){fmt.println(B, B[0], len(B))}
