package main
import "core:fmt"
best :: fn(xs: []int) -> int { return min(..xs) or_else -9 }
main :: proc() {
    a := []int{-3, 1}
    fmt.println(best(a))
}
