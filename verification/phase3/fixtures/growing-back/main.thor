package main
import "core:fmt"

main :: proc() {
    v ~:= make([dynamic]int, 1, 3)
    a := v[:]
    append(&v, 7)
    a[0] = 2
    defer fmt.println(v)
    defer append(&v, 3)
}
