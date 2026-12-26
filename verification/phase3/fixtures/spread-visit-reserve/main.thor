package main
import "core:fmt"

main :: proc() {
    a := make([dynamic]int, 2, 7)
    defer delete(a)
    a[1] = 5
    flat ~:= [..a for _ in 0..<2]
    fmt.println(flat)
}
