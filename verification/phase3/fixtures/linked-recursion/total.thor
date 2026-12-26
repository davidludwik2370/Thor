package main
import "core:fmt"

total :: proc(n: int) -> int {
    if n == 0 {
        return 0
    }
    defer fmt.println(n)
    return n + total(n-1)
}
