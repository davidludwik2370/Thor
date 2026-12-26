package main
import "core:fmt"
step :: proc(n:int) -> int { fmt.println(n); return n }
main :: proc() {
    x := 1
    defer delete(make([]int,step(x)))
    x += 2
    fmt.println(8)
}
