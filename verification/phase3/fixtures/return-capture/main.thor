package main
import "core:fmt"

mark :: proc(i: int) -> int {
    fmt.println(i)
    return i
}

work :: proc(n: int) -> (answer: int) {
    defer fmt.println(answer)
    defer answer += 100
    for i := 0; i < n; i += 1 {
        defer fmt.println(20 + i)
        if i == 0 { continue }
        switch mark(i) {
        case:
            return mark(99)
        case 1:
            fmt.println(11)
            fallthrough
        case 2:
            return mark(3)
        }
    }
    return mark(8)
}

main :: proc() {
    fmt.println(work(3))
    fmt.println(work(0))
}
