package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1, 3)
    b := a
    append(&b, 2)
    b[0] = 5
    fmt.println(a,b,cap(b))
}
