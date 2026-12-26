package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int,1,3)
    a[0] = 9
    fmt.println(a[0], pop(&a), a)
}
