package main
import "core:fmt"

main :: proc() {
    a := make([dynamic]int)
    defer delete(a)
    for i in 0..<3 { append(&a, i) }
    fmt.println(a[:])
}
