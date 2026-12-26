package main
import "core:fmt"

main :: proc() {
    read :: proc(a:[3]int,b:[]int) -> int {b[0] = 9
    return a[0]}
    x := [1,2,3]
    y := read([5,6,7],x[:])
    fmt.println(y,x)
}
