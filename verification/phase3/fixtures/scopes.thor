package main
import "core:fmt"
main :: proc() {
    x : int > 2
    y := x
    a := make([]int, 1)
    defer delete(a)
    b := a[:]
    for y < 6 {
        t :> y * 2
        b[0] = t
        y = y + 1
    }
    z : int = a[0]
    if z == 10 {
        fmt.println(z)
        return
    } else {
        fmt.println(y)
    }
}
