package main
import "core:fmt"

main :: proc() {
    a := []int{3, 4}
    v, _ := min(..a)
    _, ok := max(..a)
    fmt.println(v, ok)
}
