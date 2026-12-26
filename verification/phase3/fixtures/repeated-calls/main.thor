package main
import "core:fmt"

step :: proc(i: int) -> int {
    fmt.println(i)
    return i + 1
}

stats :: proc(a: int) -> (next: int, valid: bool) {
    defer fmt.println(valid)
    return step(a), a > 0
}

main :: proc() {
    x, y := step(1), step(2)
    x, y = y, x
    fmt.println(x)
    fmt.println(y)
    n, ok :> stats(x)
    fmt.println(n)
    fmt.println(ok)
}
