package main
import "core:fmt"

main :: proc() {
    a := []int{1, 2}
    b := []int{3}
    rows := [][]int{a, b}
    rows[0][0] = 5
    fmt.println(a[0])
}
