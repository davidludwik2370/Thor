package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int)
    b := []int{}
    n := append(&a, ..b)
    fmt.println(a, n, len(a), cap(a))
}
