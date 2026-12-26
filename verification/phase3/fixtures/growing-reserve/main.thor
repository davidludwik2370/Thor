package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 2)
    a[1] = 11
    reserve(&a, 5)
    fmt.println(a,cap(a))
    resize(&a, 6)
    fmt.println(a,cap(a))
}
