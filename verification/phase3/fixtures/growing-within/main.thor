package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1, 3)
    a[0] = 2
    v := a[:]
    reserve(&a, 2)
    resize(&a, 3)
    v[0] = 9
    a[2] = 11
    fmt.println(a, v)
    resize(&a, 1)
    resize(&a, 3)
    fmt.println(a, len(a), cap(a))
}
