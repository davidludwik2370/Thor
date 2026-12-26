package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int,1,4)
    fmt.println(len(a), a[:], a, append(&a, 2), a, len(a))
}
