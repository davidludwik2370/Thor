package main
import "core:fmt"

main :: proc() {
    v ~:= make([dynamic]int, 1, 4)
    a := v[:]
    fmt.println(v, append(&v, 4), v)
    fmt.println(a, v)
}
