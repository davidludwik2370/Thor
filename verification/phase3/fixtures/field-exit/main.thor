package main
import "core:fmt"
compute :: proc(limit: int) -> int {
    for i in 1..=3 {
        line ~:> f"i = {i}"
        defer fmt.println(line)
        if i == 1 { continue }
        if i == limit { return i }
    }
    return 0
}
main :: proc() {
    fmt.println(compute(2))
    fmt.println(compute(4))
}
