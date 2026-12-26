package main
import "core:fmt"
inc :: fn(x:int)->int { return x+1 }
apply :: fn(n:int, op:fn(x:int)->int)->int { return op(n) }
main :: proc(){ x:=3; fmt.println(apply(x,inc)) }
