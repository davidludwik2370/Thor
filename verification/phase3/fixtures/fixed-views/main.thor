package main
import "core:fmt"

replace :: proc(old: [3]int, view: []int) {
    view[-1] = 9
    fmt.println(old)
    fmt.println(view)
}

main :: proc() {
    a := [1, 2, 3]
    b := a
    tail := a[-2:]
    seen :> a[:]
    defer fmt.println(seen)
    replace(a, tail)
    fmt.println(a)
    fmt.println(b)
    a = [4, 5, 6]
    fmt.println(tail)
    tail[0] = 8
    fmt.println(seen[:2])
    a[0], a[-1] = a[-1], a[0]
    fmt.println(a)
}
