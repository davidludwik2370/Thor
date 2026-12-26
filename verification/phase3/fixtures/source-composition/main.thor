package main
import "core:fmt"

scale :: fn(n: int, big: bool) -> int {
    factor :> big ? 3 : 2
    n * factor + n
}

show :: proc(n: int) {
    defer fmt.println(n)
    value := scale(n, n > 2 && n < 10)
    if value > 10 {
        fmt.println(value)
    } else {
        fmt.println(0)
    }
}

main :: proc() {
    show(4)
    show(1)
}
