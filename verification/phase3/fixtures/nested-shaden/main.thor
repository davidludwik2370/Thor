package main
import "core:fmt"

main :: proc() {
    N :: 2
    plus :: proc(N:int) -> int {return N+1}
    fmt.println(plus(4),N)
}
