package main
import "core:fmt"
plus :: proc(n: int) -> int { fmt.println(n); return n+1 }
run :: proc(callback: proc(int) -> int, x: int) -> int { return callback(callback(x)) }
main :: proc() { fmt.println(run(plus, 3)) }
