package main
import "core:fmt"
g :: proc(x:int) -> int {return x}
main :: proc() {
    g :: proc(x:int) -> int {return x+5}
    fmt.println(g(2))
}
