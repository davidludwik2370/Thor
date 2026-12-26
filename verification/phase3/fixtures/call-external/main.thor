package main
import "core:fmt"
g :: proc(a: [2]int, b: [2]int = [2]int{12, 3}) -> int { return a[0]+b[1] }
main :: proc() { fmt.println(g([1, 2])) }
