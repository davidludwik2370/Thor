package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 3, 4)
    a[2] = 22
    resize(&a, 1)
    resize(&a, 6)
    fmt.println(a, cap(a))
}
