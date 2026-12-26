package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 2, 5)
    a[0] = 1
    b := a[:]
    clear(&a)
    append(&a, 5)
    fmt.println(a,b,cap(a))
}
