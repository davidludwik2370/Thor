package main
import "core:fmt"
f :: proc(n:int) -> int { g :: proc(n:int) -> int {return n+1}; return g(n) }
main :: proc() {
    fmt.println(f(5))
}
