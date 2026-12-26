package main
import "core:fmt"
copy :: proc(x,y:int) -> int { return 10*x + y }
main :: proc() { fmt.println(copy(3,5)) }
