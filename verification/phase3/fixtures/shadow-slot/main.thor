package main
import "core:fmt"

shadow :: proc(x: int) -> int {
    if x > 0 {
        x := x + 1
        x = x + 10
        y := 90
        x, y = y + x, x
        fmt.println(x)
        fmt.println(y)
    }
    return x
}

main :: proc() {
    fmt.println(shadow(2))
}
