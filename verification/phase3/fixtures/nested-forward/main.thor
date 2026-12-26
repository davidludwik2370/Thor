package main
import "core:fmt"

main :: proc() {
    fmt.println(plus(4))
    plus :: proc(x:int) -> int {return x+1}
}
