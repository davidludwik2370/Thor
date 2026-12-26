package main
import "core:fmt"

main :: proc() {
    five :: fn(x:int) -> int {x+5}
    fmt.println(#run five(4))
}
