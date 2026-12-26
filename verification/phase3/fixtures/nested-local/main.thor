package main
import "core:fmt"

main :: proc() {
    plus :: proc(x:int) -> int {return x+1}
    fmt.println(plus(4))
}
