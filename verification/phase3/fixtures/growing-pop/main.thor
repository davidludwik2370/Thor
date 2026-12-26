package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 0, 2)
    append(&a, 2, 11)
    v := pop(&a)
    fmt.println(v, a, cap(a))
}
