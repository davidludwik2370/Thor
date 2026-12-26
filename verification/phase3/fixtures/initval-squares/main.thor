package main
import "core:fmt"
square :: proc(x:int)->int { return x*x }
A :: [square(x) for x in 0..<10 if x%2==0]
main :: proc(){fmt.println(A)}
