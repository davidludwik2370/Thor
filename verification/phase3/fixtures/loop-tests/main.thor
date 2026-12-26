package main
import "core:fmt"
mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}
main :: proc() {
    for x in mark(0)..<mark(3) {
        fmt.println(x + 10)
    }
    n := 3
    for x in 0..<n {
        n = 1
        fmt.println(x + 20)
    }
    for x in mark(1)..=mark(2) {
        fmt.println(x + 30)
    }
}
