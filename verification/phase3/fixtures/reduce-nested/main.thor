package main
import "core:fmt"

main :: proc() {
    a := []int{5, 6}
    x, ok := min(max(2, 1), ..a)
    fmt.println(x, ok)
}
