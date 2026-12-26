package main
import "core:fmt"
import m "core:math"
main :: proc() {
    xs := []int{1, 2}
    fmt.println(m.min(..xs), m.max(**[2]int{3, 7}))
}
