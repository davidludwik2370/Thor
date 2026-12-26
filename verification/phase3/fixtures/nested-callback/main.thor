package main
import "core:fmt"
apply :: proc(k:proc(n:int)->int, x:int) -> int {return k(x)}
outer :: proc($N:int) -> int { add :: proc(x:int) -> int {return x+N}; return apply(add,1) }
main :: proc() {
    fmt.println(outer(3),outer(6))
}
