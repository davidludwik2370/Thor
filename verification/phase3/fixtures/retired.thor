package main
import "core:fmt"
main :: proc() {
    a := make([]int, 1)
    b := a[:]
    delete(a)
    x := b[0]
    fmt.println(x)
}
