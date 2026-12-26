package main
import "core:fmt"
Op :: fn(n: int) -> int
id :: fn(x: $T) -> T { x }
double :: fn(x: int) -> int { x*2 }
main :: proc() {
    left: Op = id
    right: Op = double
    left, right = right, left
    defer fmt.println(left(3))
    fmt.println(left(5), right(5))
    left = id
}
