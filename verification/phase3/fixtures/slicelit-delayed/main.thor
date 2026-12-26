package main
import "core:fmt"
pick :: proc(n: int) -> int {
    data := []int{n, 9}
    alias :> data
    defer fmt.println(alias[0])
    data[0] += 1
    if n == 0 { return alias[0] }
    return alias[0] + alias[1]
}
main :: proc() {
    fmt.println(pick(0))
    fmt.println(pick(8))
}
