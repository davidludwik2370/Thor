package main
import "core:fmt"
show :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    fmt.println(show(2) ** show(3) ** show(2))
    fmt.println(-show(3) ** 2)
    fmt.println(3 * 2 ** 3)
    fmt.println(2 ** 5 in 1..<3 ** 4)
    fmt.println(2 ** 3 ** 2)
    fmt.println(false && show(9) ** show(3) in [123])
}
