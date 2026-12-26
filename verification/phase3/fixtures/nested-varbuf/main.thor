package main
import "core:fmt"
outer :: proc($N:int) -> int { shift :: proc(v:[dynamic]int) {v[0]=N}; v ~:= make([dynamic]int,1,3); shift(v); return v[0] }
main :: proc() {
    fmt.println(outer(5),outer(9))
}
