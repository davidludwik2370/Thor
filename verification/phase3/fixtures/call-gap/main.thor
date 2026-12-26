package main
import "core:fmt"
g :: proc(a: int = 3, b: int) -> int { return a+b }
main :: proc() { fmt.println(g(b=9)) }
