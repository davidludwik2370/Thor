package main
import "core:fmt"

main :: proc() {
    f :: proc(x:int) -> int {return g(x)+1}
    g :: proc(x:int) -> int {return x+2}
    fmt.println(f(4))
}
