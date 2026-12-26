package main
import "core:fmt"
outer :: fn(x:int) -> int { add :: fn(v:int) -> int {v+1}; return add(x) }
N :: #run outer(3)
main :: proc() {
    fmt.println(N,outer(6))
}
