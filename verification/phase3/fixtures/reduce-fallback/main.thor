package main
import "core:fmt"

main :: proc() {
    a: []int
    b := [2]int{1, 4}
    fmt.println(min(7, **b, ..a) or_else 9)
}
