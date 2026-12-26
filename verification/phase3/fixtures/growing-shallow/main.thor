package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int,1,4)
    b := a
    fmt.println((a), b, append(&a, 2), a, b)
}
