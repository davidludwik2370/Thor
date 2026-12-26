package main
import "core:fmt"

main :: proc() {
    one := max(**[1]int{-4})
    values := []int{2, 4}
    lo, hi := min(..values), max(..values)
    fmt.println(one,lo,hi)
}
