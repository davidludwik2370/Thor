package main
import "core:fmt"

main :: proc() {
    read :: proc(a:[3]int,b:[]int) -> int {b[0] = 9
    return a[0]}
    via :: proc(a:[3]int,b:[]int) -> int { return read(a,b) }
    x := [1,2,3]
    y := via(x,x[:])
    fmt.println(y,x)
}
