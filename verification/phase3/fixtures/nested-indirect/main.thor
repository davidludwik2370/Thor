package main
import "core:fmt"
outer :: proc($N:int) -> int { read :: proc(a:[3]int,b:[]int) -> int {b[0] = N; return a[0]}; x := [1,2,3]; return read(x,x[:]) }
main :: proc() {
    fmt.println(outer(2),outer(9))
}
