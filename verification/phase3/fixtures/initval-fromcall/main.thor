package main
import "core:fmt"
COUNT :: twice(3)
VALUES :: [x*2 for x in 0..<COUNT if x>=2]
twice :: fn(x:int)->int { x+x }
#assert(len(VALUES)==4)
main :: proc() { fmt.println(VALUES) }
