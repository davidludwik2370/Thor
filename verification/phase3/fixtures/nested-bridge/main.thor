package main
import "core:fmt"
outer :: proc($N:int) -> int { add :: proc(x:int) -> int {return x+N}; return #run add(4) }
main :: proc() {
    fmt.println(outer(1),outer(4))
}
