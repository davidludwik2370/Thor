package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1)
    append(&a, 1)
    defer fmt.println(a)
    clear(&a)
    append(&a, 7, 8, 9)
}
