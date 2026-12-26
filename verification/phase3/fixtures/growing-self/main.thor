package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 2, 5)
    a[0], a[1] = 3,7
    append(&a, ..a[:])
    fmt.println(a)
}
