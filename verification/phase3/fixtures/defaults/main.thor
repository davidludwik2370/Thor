package main
import "core:fmt"

choose :: proc(a, b: $T, less := proc(x, y: T) -> bool { return x < y }) -> T {
    if less == nil { return a }
    if less(a, b) { return a }
    return b
}

larger :: proc(x, y: int) -> bool { return x > y }
mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}

main :: proc() {
    fmt.println(choose(mark(7), mark(3)))
    cb: proc(int, int) -> bool = larger
    fmt.println(choose(4, 6, cb))
    fmt.println(choose(9, 1, nil))
}
