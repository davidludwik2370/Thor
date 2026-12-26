package main
import "core:fmt"
combine :: proc(x, y: int, tag: string = "sum") -> int {
    fmt.println(tag)
    return x+y
}
main :: proc() {
    fmt.println(combine(2, 3))
    fmt.println(combine(tag="total", x=3, y=4))
}
