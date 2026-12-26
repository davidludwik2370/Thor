package main
import "core:fmt"

main :: proc() {
    a := [3]int{-8, 1, 3}
    b := [2]int{5, 7}
    v := min(5, **a, 0, **b)
    w := max(**a, **b)
    fmt.println(v, w)
}
