package main
import "core:fmt"
tier :: fn(x: int) -> int {
    switch x {
    case < 0: 1
    case 0, 2..<4: 2
    case: 3
    }
}
pair :: proc() -> (int, string) { return 7, "seven" }
pick :: proc(n: int) -> (int, string) {
    return switch n {
    case 1: pair()
    case: 2, "two"
    }
}
main :: proc() {
    for x in [-3, 3, 4] { fmt.println(tier(x)) }
    a, b := pick(1)
    fmt.println(a)
    fmt.println(b)
    c, d := pick(2)
    fmt.println(c)
    fmt.println(d)
    scale: f64 = switch {
    case false: 4
    case: 3.5
    }
    fmt.println(scale)
}
