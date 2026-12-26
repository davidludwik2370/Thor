package main
import "core:fmt"

main :: proc() {
    even :: proc(x:int) -> bool {if x==0 {return true}
    return odd(x-1)}
    odd :: proc(x:int) -> bool {if x==0 {return false}
    return even(x-1)}
    fmt.println(even(4),odd(5))
}
