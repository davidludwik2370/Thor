package main
import "core:fmt"
outer :: proc($N:int) -> int {
    add :: proc(x:int) -> int {return x+N}
    sub :: proc(x:int) -> int {return x-N}
    k := add
    v := k(2)
    k = sub
    return v*k(2)
}
main :: proc() {
    fmt.println(outer(3),outer(6))
}
