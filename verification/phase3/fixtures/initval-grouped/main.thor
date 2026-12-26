package main
import "core:fmt"
A :: [x*2 for x in 1..=4]
B :: [x+1 for x in A]
main :: proc(){fmt.println(B)}
