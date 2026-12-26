package main
import "core:fmt"
scale :: fn(n:int) -> int { 4*n }
bias :: fn(n:int) -> int { 3+n }
main :: proc() {
    y := #run bias(scale(5))
    fmt.println(y)
}
