package main
import "core:fmt"
pair :: proc(flag: bool) -> (x, y: int) {
    defer fmt.println(x, y)
    defer x += 10
    defer y += 20
    if flag { return 1, 2 }
    x = 3
    y = 4
    return
}
main :: proc() {
    a, b := pair(true)
    fmt.println(a, b)
    c, d := pair(false)
    fmt.println(c, d)
}
