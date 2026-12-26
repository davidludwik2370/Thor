package main
import "core:fmt"

main :: proc() {
    f :: proc(x:int) -> int {if x == 0 {return 1}
    return x*f(x-1)}
    fmt.println(f(4))
}
