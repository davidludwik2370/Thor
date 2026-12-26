package main
import "core:fmt"

main :: proc() {
    f :: proc(x:int) -> int {g :: proc(x:int) -> int {return x+1}
    return g(x)}
    fmt.println(f(1))
}
