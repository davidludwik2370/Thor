package main
import "core:fmt"
main :: proc() {
    a ~:= make([]int, 4)
    b := a[1:4]
    c := b[1:2]
    c[0] = 7
    fmt.println(a[2])
    fmt.println(b[1])
}
