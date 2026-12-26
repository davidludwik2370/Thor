package main
import "core:fmt"

main :: proc() {
    add :: proc(x:int) -> int {return x+4}
    fmt.println(#run add(4))
}
