package main
import "core:fmt"

main :: proc() {
    a ~:> make([dynamic]int, 3)
    fmt.println(len(a), cap(a), a[:])
}
