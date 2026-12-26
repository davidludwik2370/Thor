package main
import "core:fmt"

main :: proc() {
    bias :: 3
    bigger :: fn(x:int)->int {x+bias}
    fmt.println(bigger(2))
}
