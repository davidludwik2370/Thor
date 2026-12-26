package main
import "core:fmt"
outer :: proc(v:[]int) -> int { inc :: proc(n:int) -> int {return n+1}; return inc(v[0]) }
main :: proc() {
    x := [7,8]
    y :> [2,3]
    fmt.println(outer(x[:]),outer(y[:]))
}
