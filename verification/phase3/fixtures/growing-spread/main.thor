package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1)
    b := []int{3,4}
    n := append(&a, ..b)
    fmt.println(a, n, cap(a))
}
