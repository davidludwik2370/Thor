package main
import "core:fmt"

main :: proc() {
    a ~:= make([dynamic]int, 1, 2)
    a[0] = 3
    b := a[:]
    append(&a, 4)
    b[0] = 7
    fmt.println(a,b,len(a),cap(a))
    append(&a, 8)
    fmt.println(a,cap(a))
}
