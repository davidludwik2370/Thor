package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1)
    fmt.println(cap(a), len(a), len(a)+3, append(&a, 2), cap(a), len(a))
}
