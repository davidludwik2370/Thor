package main
import "core:fmt"

pair :: proc(v: int) -> (left, right: int) {
    defer fmt.println(left)
    fmt.println(v)
    if v < 0 {
        right = 9
        return
    }
    return v, v+1
}

forward :: proc(n: int) -> (int, int) {
    return pair(n)
}

main :: proc() {
    a, b := forward(4)
    fmt.println(a)
    fmt.println(b)
    a, b = pair(-1)
    fmt.println(a)
    fmt.println(b)
}
