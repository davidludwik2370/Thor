package main
import "core:fmt"

main :: proc() {
    plus :: proc(x:int) -> int {return x+N}
    N :: 4
    fmt.println(plus(6))
}
