package main
import "core:fmt"

mark :: proc(i: int) -> int { fmt.println(i); return i }
pair :: proc() -> (int, int, bool) { fmt.println(8); return 44, 45, false }
read :: proc() -> (int, bool) { return 44, false }

attempt :: proc() -> (n: int, ok: bool) {
    n, ok = 3, true
    defer fmt.println(n, ok)
    n = read() or_return
    return n, true
}

main :: proc() {
    switch 1 {
    case 1:
        fmt.println(11)
        fallthrough
    }
    fmt.println(22)
    xs := [2]int{10, 20}
    for x in 1..=2 {
        xs[mark(0)], _ = switch mark(x) {
        case mark(2)..<mark(4): pair() or_else (mark(7), _)
        case: break
        }
        fmt.println(xs[0])
    }
    n, ok := attempt()
    fmt.println(n, ok)
}
