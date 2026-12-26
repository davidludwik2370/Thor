package main
import "core:fmt"
inc :: proc(x: int) -> int { return x+1 }
main :: proc() {
    n := #run inc(4)
    defer fmt.println(n)
    n += 1
}
