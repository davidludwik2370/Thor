package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 0, 3)
    fmt.println(len(a), cap(a))
    append(&a, 17)
    fmt.println(a,cap(a))
}
