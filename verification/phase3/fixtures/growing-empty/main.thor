package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int)
    fmt.println(a, len(a), cap(a))
    append(&a, 5)
    fmt.println(a, len(a), cap(a))
}
