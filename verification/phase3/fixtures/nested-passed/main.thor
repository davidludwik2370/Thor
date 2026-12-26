package main
import "core:fmt"
outer :: proc($N:int) -> int { add :: fn(x,v:int) -> int {return x+v}; return #run add(4,N) }
main :: proc() {
    fmt.println(outer(1),outer(4))
}
