package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 2)
    a[0] = 8
    b := a
    append(&a, 7)
    fmt.println(len(b), cap(b), a)
}
