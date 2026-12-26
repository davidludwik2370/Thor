package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1, 4)
    v := a[:]
    a[0] = 4
    fmt.println(a, append(&a, pop(&a)), a, v)
}
