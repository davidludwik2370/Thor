package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 2)
    append(&a, 1, 2, 3)
    fmt.println(a,cap(a))
}
