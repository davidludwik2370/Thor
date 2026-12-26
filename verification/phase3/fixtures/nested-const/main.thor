package main
import "core:fmt"

main :: proc() {
    N :: 4
    plus :: proc(x:int) -> int {return x+N}
    fmt.println(plus(6))
}
