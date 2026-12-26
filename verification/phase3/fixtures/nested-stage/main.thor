package main
import "core:fmt"
f :: proc($N:int, value:int) -> int { g :: proc(n:int) -> int {return N+n}; return g(value) }
main :: proc() {
    fmt.println(f(3,2),f(6,2))
}
