package main
import "core:fmt"
probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
Allowed :: int
identity :: proc(x: $T) -> T where T in [Allowed, bool] {
    fmt.println(92)
    return x
}
