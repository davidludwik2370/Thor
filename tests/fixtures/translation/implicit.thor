package main
import "core:fmt"
inc :: fn(n:int)->int { n+1 }
main :: proc() {
 x: int = 2
 fmt.println(inc(x))
}
