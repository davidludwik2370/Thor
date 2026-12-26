package main
import "core:fmt"

show :: proc(b: bool) {
    x :> (10000000000000000.0 + 1.0) - 10000000000000000.0
    defer fmt.println(x)
    fmt.println(0.1 + 0.2)
    fmt.println(0.1 + 0.2 == 0.3 ? 7 : 9)
    fmt.println(2 + 3.5 * 4)
    fmt.println(-(-0.0) * -5.0)
    fmt.println(9223372036854775808 - 1)
    fmt.println(-9223372036854775808)
    fmt.println(b ? 0.2 * (1.5 + 0.5) : -0.0)
}

main :: proc() {
    show(true)
    show(false)
}
